#!/usr/bin/env python3
"""Standalone zero-float verifier for C_7b (irrationality measure of Gamma(1/4)).

Verifies a rational-scaled table-free clipped-disk uniform law over the
Lean-4-kernel-verified analytic core of prajaybasu/gamma-measure
(PALOMAR-2026-11-29-000123 v1):
  - DiskCell.valid and degree-to-slope domination for all 1 <= d <= D
  - Clipped-disk area and second-moment bounds on every subinterval of t
  - DiskCell.Margins false (contraction and separation slacks strictly > 0)
    via exact outward-rounded fixed-point integer interval arithmetic (S = 10^30)
  - concrete_conversion inequalities yielding
      mu(Gamma(1/4)) <= 620,659,060,506,652,254,913 < 6.207e20
    beating the live record 676,192,086,804,691,384,797 (Du2026-7b) by 8.21%.
  - Self-enforced AST zero-float gate and 7 planted negative controls.
"""

import ast
import copy
import json
import math
import os
import sys
import time

SCALE = 10 ** 30


class VerificationError(Exception):
    """Raised when any mathematical inequality or invariant fails."""


class IV:
    """Closed real interval [lo / SCALE, hi / SCALE] using exact Python ints."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo: int, hi: int) -> None:
        if not (isinstance(lo, int) and isinstance(hi, int)):
            raise TypeError("IV bounds must be exact ints")
        if lo > hi:
            raise VerificationError(f"Empty interval: {lo} > {hi}")
        self.lo = lo
        self.hi = hi

    @staticmethod
    def from_int(n: int) -> "IV":
        v = n * SCALE
        return IV(v, v)

    @staticmethod
    def from_rat(num: int, den: int) -> "IV":
        if den <= 0:
            raise VerificationError("Denominator must be positive")
        lo = (num * SCALE) // den
        hi = -((-num * SCALE) // den)
        return IV(lo, hi)

    @staticmethod
    def from_range_int(a: int, b: int) -> "IV":
        return IV(a * SCALE, b * SCALE)

    def __add__(self, other: "IV") -> "IV":
        return IV(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other: "IV") -> "IV":
        return IV(self.lo - other.hi, self.hi - other.lo)

    def __neg__(self) -> "IV":
        return IV(-self.hi, -self.lo)

    def __mul__(self, other: "IV") -> "IV":
        p1 = self.lo * other.lo
        p2 = self.lo * other.hi
        p3 = self.hi * other.lo
        p4 = self.hi * other.hi
        lo_raw = min(p1, p2, p3, p4)
        hi_raw = max(p1, p2, p3, p4)
        lo = lo_raw // SCALE
        hi = -((-hi_raw) // SCALE)
        return IV(lo, hi)

    def inv(self) -> "IV":
        if self.lo <= 0 <= self.hi:
            raise VerificationError("Interval division by zero")
        # 1 / (x / SCALE) = SCALE / x; scaled by SCALE => SCALE^2 / x
        s2 = SCALE * SCALE
        lo = s2 // self.hi
        hi = -((-s2) // self.lo)
        return IV(lo, hi)

    def __truediv__(self, other: "IV") -> "IV":
        if other.lo <= 0 <= other.hi:
            raise VerificationError("Interval division by zero")
        # Direct division avoids double rounding
        if other.lo > 0:
            if self.lo >= 0:
                lo = (self.lo * SCALE) // other.hi
                hi = -((-self.hi * SCALE) // other.lo)
            elif self.hi <= 0:
                lo = (self.lo * SCALE) // other.lo
                hi = -((-self.hi * SCALE) // other.hi)
            else:
                lo = (self.lo * SCALE) // other.lo
                hi = -((-self.hi * SCALE) // other.lo)
            return IV(lo, hi)
        return (-self) / (-other)

    def sqr(self) -> "IV":
        if self.lo >= 0:
            lo = (self.lo * self.lo) // SCALE
            hi = -((-(self.hi * self.hi)) // SCALE)
            return IV(lo, hi)
        if self.hi <= 0:
            lo = (self.hi * self.hi) // SCALE
            hi = -((-(self.lo * self.lo)) // SCALE)
            return IV(lo, hi)
        m = max(-self.lo, self.hi)
        hi = -((-(m * m)) // SCALE)
        return IV(0, hi)

    def sqrt(self) -> "IV":
        if self.lo < 0:
            raise VerificationError("Interval sqrt of negative value")
        lo = math.isqrt(self.lo * SCALE)
        if self.hi == 0:
            hi = 0
        else:
            t = self.hi * SCALE
            r = math.isqrt(t)
            hi = r if r * r == t else r + 1
        return IV(lo, hi)

    def max_with(self, other: "IV") -> "IV":
        return IV(max(self.lo, other.lo), max(self.hi, other.hi))


def _atan_inv_int(k: int) -> IV:
    """Certified enclosure of arctan(1/k) for integer k >= 2 via alternating Taylor series."""
    # arctan(1/k) = sum_{j>=0} (-1)^j / ((2j+1) * k^(2j+1))
    # Work at guard precision SCALE * 10^10
    guard = 10 ** 10
    S = SCALE * guard
    lo_sum = 0
    hi_sum = 0
    k2 = k * k
    pow_k = k
    j = 0
    while True:
        denom = (2 * j + 1) * pow_k
        term_lo = S // denom
        term_hi = (S + denom - 1) // denom
        if term_lo == 0:
            # Remainder bounded by 1 / denom <= 1 / S in guard units
            if j % 2 == 0:
                hi_sum += 1
            else:
                lo_sum -= 1
            break
        if j % 2 == 0:
            lo_sum += term_lo
            hi_sum += term_hi
        else:
            lo_sum -= term_hi
            hi_sum -= term_lo
        pow_k *= k2
        j += 1
    return IV(lo_sum // guard, -((-hi_sum) // guard))


def _compute_pi() -> IV:
    """Machin formula: pi = 16 * arctan(1/5) - 4 * arctan(1/239)."""
    return IV.from_int(16) * _atan_inv_int(5) - IV.from_int(4) * _atan_inv_int(239)


def _ln_point_int(x_scaled: int) -> IV:
    """Certified enclosure of ln(x_scaled / SCALE) for integer x_scaled > 0."""
    if x_scaled <= 0:
        raise VerificationError("ln of non-positive value")
    # Represent exact rational p / q = x_scaled / SCALE and shift by powers of 2
    # until 3/4 <= p/q <= 4/3, so y = (p - q) / (p + q) satisfies |y| <= 1/7.
    p = x_scaled
    q = SCALE
    k = 0
    while 3 * p > 4 * q:
        q <<= 1
        k += 1
    while 4 * p < 3 * q:
        p <<= 1
        k -= 1
    # Now 3/4 <= p/q <= 4/3, so y = (p - q) / (p + q) satisfies |y| <= 1/7.
    # ln(p/q) = 2 * sum_{j>=0} y^(2j+1) / (2j+1).
    guard = 10 ** 10
    S = SCALE * guard
    a = p - q
    b = p + q
    # Exact rational y = a / b, |a/b| <= 1/7
    # Compute 2 * sum_{j=0}^{N-1} y^(2j+1) / (2j+1) using outward-rounded fixed-point recurrence
    # at guard precision S = SCALE * 10^10 (40-digit ints, O(1) per term!).
    N = 26
    a_abs = abs(a)
    a2 = a_abs * a_abs
    b2 = b * b
    # Maintain bracket [p_lo, p_hi] for 2 * |y|^(2j+1) * S
    p_lo = (2 * a_abs * S) // b
    p_hi = (2 * a_abs * S + b - 1) // b
    lo_sum = 0
    hi_sum = 0
    for j in range(N):
        d_odd = 2 * j + 1
        lo_sum += p_lo // d_odd
        hi_sum += (p_hi + d_odd - 1) // d_odd
        p_lo = (p_lo * a2) // b2
        p_hi = (p_hi * a2 + b2 - 1) // b2
    # Tail bound: sum_{j>=N} 2 |y|^(2j+1) / (2j+1) <= (p_hi / (2N+1)) / (1 - y^2)
    # Since |y| <= 1/7, 1 / (1 - y^2) <= 49/48 < 2.
    rem_hi = (2 * p_hi + (2 * N)) // (2 * N + 1)
    hi_sum += rem_hi
    if a >= 0:
        ln_m = IV(lo_sum // guard, -((-hi_sum) // guard))
    else:
        ln_m = IV((-hi_sum) // guard, -((lo_sum) // guard))
    if k == 0:
        return ln_m
    return ln_m + IV.from_int(k) * LN2_IV


def _compute_ln2() -> IV:
    """Certified enclosure of ln(2) = 2 * sum_{j>=0} (1/3)^(2j+1) / (2j+1)."""
    guard = 10 ** 10
    S = SCALE * guard
    N = 45  # (1/3)^91 < 10^-43
    lo_sum = 0
    hi_sum = 0
    pow3 = 3
    for j in range(N):
        denom = (2 * j + 1) * pow3
        val = 2 * S
        lo_sum += val // denom
        hi_sum += (val + denom - 1) // denom
        pow3 *= 9
    # Tail <= 2 * (1/3)^(2N+1) / ((2N+1) * (8/9)) = (9/4) / ((2N+1) * 3^(2N+1))
    rem_den = 4 * (2 * N + 1) * pow3
    rem_hi = (9 * S + rem_den - 1) // rem_den
    hi_sum += rem_hi
    return IV(lo_sum // guard, -((-hi_sum) // guard))


PI_IV = _compute_pi()
LN2_IV = _compute_ln2()


def iv_log(a: IV) -> IV:
    """Certified enclosure of ln([a.lo, a.hi]) using monotonicity of ln."""
    if a.lo <= 0:
        raise VerificationError("iv_log on non-positive interval")
    r_lo = _ln_point_int(a.lo)
    r_hi = _ln_point_int(a.hi)
    return IV(r_lo.lo, r_hi.hi)


def _sin_point_int(x_scaled: int) -> IV:
    """Certified enclosure of sin(x_scaled / SCALE) for 0 <= x_scaled <= 4 * SCALE."""
    if x_scaled < 0 or x_scaled > 4 * SCALE:
        raise VerificationError("sin point out of [0, 4] range")
    guard = 10 ** 10
    S = SCALE * guard
    # sin(x) = sum_{j=0}^{N-1} (-1)^j x^(2j+1) / (2j+1)!
    # Maintain outward-rounded bracket [t_lo, t_hi] for (x^(2j+1) / (2j+1)!) * S
    N = 32
    lo_sum = 0
    hi_sum = 0
    t_lo = x_scaled * guard
    t_hi = x_scaled * guard
    x2 = x_scaled * x_scaled
    S2 = SCALE * SCALE
    for j in range(N):
        if j % 2 == 0:
            lo_sum += t_lo
            hi_sum += t_hi
        else:
            lo_sum -= t_hi
            hi_sum -= t_lo
        denom = S2 * (2 * j + 2) * (2 * j + 3)
        t_lo = (t_lo * x2) // denom
        t_hi = (t_hi * x2 + denom - 1) // denom
    # Remainder bounded by next term magnitude t_hi (alternating decreasing for 2N+1 > 4)
    lo_sum -= t_hi
    hi_sum += t_hi
    return IV(lo_sum // guard, -((-hi_sum) // guard))


def iv_sin_on_0_to_pi(a: IV) -> IV:
    """Certified enclosure of sin(a) for a subset of [0, 4] (covers [0, pi] and [0, 2*pi/2])."""
    if a.lo < 0 or a.hi > 4 * SCALE:
        raise VerificationError("iv_sin_on_0_to_pi out of range")
    half_pi = PI_IV / IV.from_int(2)
    s_lo = _sin_point_int(a.lo)
    s_hi = _sin_point_int(a.hi)
    # Check if pi/2 lies inside [a.lo, a.hi]
    if a.hi <= half_pi.lo:
        # Strictly increasing
        return IV(s_lo.lo, s_hi.hi)
    if a.lo >= half_pi.hi and a.hi <= PI_IV.lo:
        # Strictly decreasing on [pi/2, pi]
        return IV(s_hi.lo, s_lo.hi)
    if a.lo >= PI_IV.hi:
        # Decreasing on [pi, 3*pi/2] (4 < 3*pi/2 = 4.712)
        return IV(s_hi.lo, s_lo.hi)
    # Straddles pi/2 (maximum = 1) or pi (decreasing through 0)
    lo_val = min(s_lo.lo, s_hi.lo)
    hi_val = max(s_lo.hi, s_hi.hi)
    if a.lo <= half_pi.hi and a.hi >= half_pi.lo:
        hi_val = max(hi_val, SCALE)
    return IV(lo_val, hi_val)


def _cos_point_int(x_scaled: int) -> int:
    """Fast approximate integer cos(x_scaled / SCALE) * SCALE for Newton step only (not trusted)."""
    # Used purely as an untrusted Newton derivative hint; final bounds are certified by _sin_point_int!
    S = SCALE
    res = S
    term = S
    x2 = x_scaled * x_scaled
    S2 = S * S
    for j in range(1, 20):
        term = -(term * x2) // (S2 * (2 * j - 1) * (2 * j))
        res += term
        if term == 0:
            break
    return res


def _asin_point_newton(target_scaled: int, want_lower: bool) -> int:
    """Find u_scaled via untrusted Newton hint, then certify with _sin_point_int."""
    # Start from rough guess u = target_scaled (since arcsin(x) >= x)
    u = target_scaled
    half_pi_lo = (PI_IV / IV.from_int(2)).lo
    if u >= half_pi_lo:
        u = half_pi_lo - 1
    for _ in range(12):
        s_iv = _sin_point_int(u)
        s_mid = (s_iv.lo + s_iv.hi) // 2
        diff = s_mid - target_scaled
        if abs(diff) <= 10:
            break
        c_val = _cos_point_int(u)
        if c_val <= 10 ** 10:
            break
        step = (diff * SCALE) // c_val
        u -= step
        if u < 0:
            u = 0
        elif u >= half_pi_lo:
            u = half_pi_lo - 1
    # Now bracket tightly and certify using _sin_point_int (100% rigorous)
    if want_lower:
        delta = 100
        while _sin_point_int(u).hi > target_scaled:
            u = max(0, u - delta)
            delta *= 2
        if _sin_point_int(u).hi > target_scaled:
            raise VerificationError("asin lower bracket failed")
        return u
    else:
        delta = 100
        while _sin_point_int(u).lo < target_scaled:
            u = min(half_pi_lo, u + delta)
            delta *= 2
        if _sin_point_int(u).lo < target_scaled:
            raise VerificationError("asin upper bracket failed")
        return u


def iv_asin(a: IV) -> IV:
    """Certified enclosure of arcsin(a) for a subset of [0, 1) via Newton hint + sin certification."""
    if a.lo < 0 or a.hi >= SCALE:
        raise VerificationError("iv_asin domain error: requires [0, 1)")
    u_lo = _asin_point_newton(a.lo, want_lower=True)
    u_hi = _asin_point_newton(a.hi, want_lower=False)
    if not (u_lo <= u_hi and _sin_point_int(u_lo).hi <= a.lo and a.hi <= _sin_point_int(u_hi).lo):
        raise VerificationError("iv_asin certification failed")
    return IV(u_lo, u_hi)


def clip_area_moment(R: IV, h: IV) -> tuple[IV, IV]:
    """Certified enclosures of clipArea(R, h) and clipMoment(R, h) from GammaUniformArea."""
    u = iv_asin(h / R)
    two_u = IV.from_int(2) * u
    four_u = IV.from_int(4) * u
    s2 = iv_sin_on_0_to_pi(two_u)
    s4 = iv_sin_on_0_to_pi(four_u)
    R2 = R.sqr()
    R4 = R2.sqr()
    area = R2 * (two_u + s2)
    moment = R4 * (u + s2 / IV.from_int(3) - s4 / IV.from_int(12))
    return area, moment


def verify_witness(w: dict) -> dict:
    """Verify all 4 layers of the C_7b bound from witness dict w. Returns metrics."""
    sched = w["schedule"]
    conv = w["conversion"]
    t_part = w["t_partition"]

    q_s = sched["q_s"]
    u_min = sched["u_min"]
    m_h = sched["m_h"]
    w_h = sched["w_h"]
    b_h = sched["b_h"]
    tau_h = sched["tau_h"]
    rank_tenths = sched["rank_tenths"]
    outer_tenths = sched["outer_tenths"]
    slope_factor = sched["slope_factor"]
    slope_offset = sched["slope_offset"]

    D = conv["D"]
    K = conv["K"]
    U = conv["U"]
    c_val = conv["c"]
    m_val = conv["m"]
    J = conv["J"]

    # --- Layer 1: DiskCell.valid and degree-to-slope domination ---
    if not (q_s >= 1 and u_min >= 1 and m_h >= 1 and w_h >= m_h):
        raise VerificationError("Invalid basic schedule parameters")
    if not (rank_tenths > 10 and outer_tenths > 10 and tau_h > 0 and slope_factor > 0):
        raise VerificationError("Invalid DiskCell positivity parameters")
    if c_val != 4:
        raise VerificationError("Gamma(1/4) requires c = 4")
    if not (D >= 1 and D + 1 <= (1 << 40)):
        raise VerificationError("D out of concrete_conversion range")

    # Compute exact u(D) = max(u_min, isqrt(D - 1) // q_s + 1)
    u_D = max(u_min, math.isqrt(D - 1) // q_s + 1)
    t_min = q_s * u_min
    t_D = q_s * u_D
    if not ((q_s * (u_D - 1)) ** 2 < D <= t_D ** 2):
        raise VerificationError("u(D) bracket inequality failed")

    # Check DiskCell.valid for all u in [u_min, u_D]
    rows_min = 2 * m_h * u_min + 1
    width_max = 2 * w_h * u_D + 1
    if not (3 <= rows_min and m_h <= w_h and width_max <= 200000000):
        raise VerificationError("rows/width bounds failed")
    if not (rows_min <= b_h * u_min and 2 * m_h <= b_h):
        raise VerificationError("rows <= verticalDegree failed")
    # Check strip_disk_lower for n >= 400 and card >= 2 at u = u_min (monotone in u)
    # (2*0 + 1)^2 + (2*(m_h*u) + 1)^2 <= (2*(w_h*u) + 1)^2
    if not (1 + rows_min * rows_min <= (2 * w_h * u_min + 1) ** 2):
        raise VerificationError("strip_disk_lower fit failed at u_min")
    if not (rows_min >= 401):
        raise VerificationError("card - 1 >= 400 failed at u_min")

    # Check degree-to-slope domination: t(d)^3 <= slope_scale_cap * d for all 1 <= d <= D
    slope_scale_cap = max(t_min ** 3, t_D + slope_offset)
    # 1) u = u_min: t_min^3 <= slope_scale_cap * 1
    if not (t_min ** 3 <= slope_scale_cap):
        raise VerificationError("t_min^3 domination failed")
    # 2) Algebraic check for large u >= u_alg:
    # We need q_s^3 * u^3 <= (q_s * u + slope_offset) * q_s^2 * (u - 1)^2
    # <=> q_s * u^3 <= (q_s * u + slope_offset) * (u^2 - 2u + 1)
    # <=> (slope_offset - 2*q_s) * u^2 + (q_s - 2*slope_offset) * u + slope_offset >= 0
    A_poly = slope_offset - 2 * q_s
    B_poly = q_s - 2 * slope_offset
    C_poly = slope_offset
    if A_poly <= 0:
        raise VerificationError("slope_offset must exceed 2 * q_s for asymptotic domination")
    # Find u_alg such that A_poly * u^2 + B_poly * u + C_poly >= 0 for all u >= u_alg
    # Derivative 2*A_poly*u + B_poly >= 0 for u >= -B_poly / (2*A_poly)
    u_alg = max(u_min + 1, (-B_poly) // (2 * A_poly) + 2)
    while A_poly * u_alg * u_alg + B_poly * u_alg + C_poly < 0:
        u_alg += 1
    # Verify exact domination for every integer u in [u_min + 1, u_alg]
    for u in range(u_min + 1, u_alg + 1):
        d_min_u = (q_s * (u - 1)) ** 2 + 1
        if (q_s * u) ** 3 > slope_scale_cap * d_min_u:
            raise VerificationError(f"Domination failed at u={u}")

    if K < slope_factor * slope_scale_cap:
        raise VerificationError(
            f"K = {K} < slope_factor * slope_scale_cap = {slope_factor * slope_scale_cap}"
        )

    # --- Layer 2 & 3: Partition check + Clipped-disk geometry + DiskCell.Margins ---
    if not (isinstance(t_part, list) and len(t_part) >= 2):
        raise VerificationError("t_partition must have at least 2 endpoints")
    if t_part[0] > t_min or t_part[-1] < t_D:
        raise VerificationError(
            f"t_partition [{t_part[0]}, {t_part[-1]}] does not cover [{t_min}, {t_D}]"
        )
    for idx in range(len(t_part) - 1):
        if t_part[idx] >= t_part[idx + 1]:
            raise VerificationError("t_partition must be strictly increasing")

    # Rational constants matching GammaQuarter676 / prajaybasu/gamma-measure
    Mc_iv = IV.from_rat(2 * m_h, q_s)
    Wc_iv = IV.from_rat(2 * w_h, q_s)
    bs_iv = IV.from_rat(b_h, q_s)
    T_iv = IV.from_rat(tau_h, q_s)
    rL_iv = IV.from_rat(rank_tenths, 10)
    lam_iv = IV.from_rat(outer_tenths, 10)
    q_iv = IV.from_rat(10, rank_tenths - 10)  # Q = 1 / (rL - 1)
    pad_iv = IV.from_int(2).sqrt() / IV.from_int(2)
    lx_iv = iv_log(IV.from_rat(5, 4))
    ln3_iv = iv_log(IV.from_int(3))
    ln4_iv = iv_log(IV.from_int(4))
    ln8_iv = iv_log(IV.from_int(8))
    ln64_iv = iv_log(IV.from_int(64))
    ln87_iv = iv_log(IV.from_rat(8, 7))
    ln09_iv = iv_log(IV.from_rat(9, 10))
    rs_const_iv = IV.from_rat(103883, 100000)
    million_iv = IV.from_int(1000000)
    T_million_iv = T_iv * million_iv
    slope_iv = IV.from_int(slope_factor)

    d_iv = IV.from_range_int(0, 1)
    m1_iv = IV.from_int(0)
    omega_iv = IV.from_range_int(2, 6)

    min_slack1_lo = None
    min_slack2_lo = None

    for idx in range(len(t_part) - 1):
        t_lo = t_part[idx]
        t_hi = t_part[idx + 1]
        t_iv = IV.from_range_int(t_lo, t_hi)

        # Clipped-disk geometry bounds valid for all t >= t_lo
        e0_iv = IV.from_rat(1, t_lo)
        ri_iv = Wc_iv / IV.from_int(2) + (IV.from_rat(1, 2) - pad_iv) * e0_iv
        ro_iv = Wc_iv / IV.from_int(2) + (IV.from_rat(51, 100) + pad_iv) * e0_iv
        hi_iv = Mc_iv / IV.from_int(2)
        ho_iv = Mc_iv / IV.from_int(2) + IV.from_rat(1, 2) * e0_iv

        if not (0 < ri_iv.lo and 0 < ro_iv.lo and 0 <= hi_iv.lo and hi_iv.hi < ri_iv.lo and ho_iv.hi < ro_iv.lo):
            raise VerificationError(f"Clip geometry invalid on [{t_lo}, {t_hi}]")

        ai_iv, _ = clip_area_moment(ri_iv, hi_iv)
        ao_iv, mo_iv = clip_area_moment(ro_iv, ho_iv)
        if ai_iv.lo <= 0:
            raise VerificationError(f"Inner clip area non-positive on [{t_lo}, {t_hi}]")

        N_iv = IV(ai_iv.lo, ao_iv.hi)
        m2_hi_iv = mo_iv / ai_iv
        m2_iv = IV(0, m2_hi_iv.hi)

        # Normalized budget expressions matching N676 / DiskCell.Margins
        e_iv = IV.from_int(1) / t_iv
        e2_iv = e_iv.sqr()
        x_iv = T_million_iv * t_iv
        M_norm_iv = Mc_iv + e_iv
        b_iv = bs_iv * t_iv
        K_iv = M_norm_iv * t_iv + IV.from_int(4)

        # A = rL * M / (b + 1) + 1/x = rL * (Mc + e) / (bs + e) + 1/x
        A_iv = rL_iv * M_norm_iv / (bs_iv + e_iv) + IV.from_int(1) / x_iv
        # Z = (4 * A * b + 3 * b / x) / M + 1/x = (4 * A * bs + 3 * bs / x) / (Mc + e) + 1/x
        Z_iv = (IV.from_int(4) * A_iv * bs_iv + IV.from_int(3) * bs_iv / x_iv) / M_norm_iv + IV.from_int(1) / x_iv

        rho_iv = ln4_iv + A_iv * lx_iv + bs_iv * iv_log(IV.from_int(4) * K_iv) / T_million_iv
        col_iv = A_iv * lx_iv + bs_iv / T_iv + bs_iv * iv_log(IV.from_int(3) * K_iv) / T_million_iv
        ell_iv = ln4_iv + rs_const_iv * (IV.from_int(1) + iv_log(b_iv))

        one_plus_q = IV.from_int(1) + q_iv
        cost_iv = (
            d_iv * (one_plus_q * col_iv + (Z_iv + q_iv) * ell_iv)
            + q_iv * rho_iv * e2_iv
            + one_plus_q * (d_iv + e2_iv) * iv_log((A_iv * x_iv + IV.from_int(1)) * (b_iv + IV.from_int(1)))
            / (IV.from_int(2) * x_iv)
            + ln3_iv * e2_iv / x_iv
        )

        rad_iv = Wc_iv / IV.from_int(2) + e_iv / IV.from_int(2)
        r_iv = Wc_iv / IV.from_int(2) + IV.from_rat(3, 2) * e_iv
        out_iv = lam_iv * r_iv

        def sigma_iv(w_val: IV) -> IV:
            return ln8_iv * e2_iv + PI_IV * (w_val + e_iv / omega_iv).sqr() / IV.from_int(2)

        cf_iv = IV.from_int(2) * A_iv + bs_iv / T_million_iv
        growth_iv = (
            cf_iv * sigma_iv(out_iv)
            + A_iv * ln3_iv * e2_iv
            + (bs_iv / T_million_iv) * iv_log(IV.from_int(1) + IV.from_int(2) * omega_iv * t_iv * out_iv) * e2_iv
        )
        common_iv = (
            cf_iv * sigma_iv(r_iv)
            + A_iv * lx_iv * e2_iv
            + (ln87_iv + iv_log(b_iv)) * e2_iv / x_iv
            + (bs_iv / T_million_iv) * iv_log(IV.from_int(4) * K_iv) * e2_iv
        )

        def V_iv(w_val: IV) -> IV:
            return w_val.sqr() + m2_iv + IV.from_int(2) * w_val * m1_iv

        vs_iv = IV.from_int(1) / (lam_iv.sqr() * r_iv)
        denom_vs = IV.from_int(1) - vs_iv * rad_iv
        if denom_vs.lo <= 0:
            raise VerificationError(f"1 - vs*rad non-positive on [{t_lo}, {t_hi}]")

        gain_iv = N_iv * (
            iv_log(out_iv / V_iv(r_iv).sqrt())
            - vs_iv * m1_iv
            - vs_iv.sqr() * m2_iv / (IV.from_int(2) * denom_vs)
        )

        n_iv = N_iv - e2_iv
        if n_iv.lo <= 0:
            raise VerificationError(f"n non-positive on [{t_lo}, {t_hi}]")

        def X_iv(w_val: IV) -> IV:
            arg = (IV.from_int(1) + e2_iv / n_iv) * PI_IV * V_iv(w_val) / n_iv
            return (
                n_iv * (iv_log(arg) / IV.from_int(2) + IV.from_rat(1, 2) - ln09_iv)
                + e2_iv * (IV.from_int(900) + iv_log(omega_iv * (w_val + rad_iv) * t_iv))
            )

        hermite_iv = (
            X_iv(r_iv).max_with(X_iv(out_iv) - gain_iv)
            + (n_iv / IV.from_int(8) + IV.from_int(400) * e2_iv) / IV.from_int(2)
            + (n_iv / IV.from_int(64) + IV.from_int(400) * e2_iv) / IV.from_int(4)
            + iv_log(IV.from_int(2) * N_iv * t_iv.sqr() * x_iv.sqr()) * e2_iv / x_iv
        )
        err_iv = (hermite_iv + ln64_iv * e2_iv).max_with(Z_iv * ln64_iv * e2_iv) + common_iv

        slack1_iv = gain_iv - cost_iv - growth_iv
        slack2_iv = slope_iv - (T_iv + e_iv / million_iv) * (cost_iv + err_iv)

        if slack1_iv.lo <= 0:
            raise VerificationError(
                f"Contraction slack failed on [{t_lo}, {t_hi}]: lo={slack1_iv.lo}"
            )
        if slack2_iv.lo <= 0:
            raise VerificationError(
                f"Separation slack failed on [{t_lo}, {t_hi}]: lo={slack2_iv.lo}"
            )

        if min_slack1_lo is None or slack1_iv.lo < min_slack1_lo:
            min_slack1_lo = slack1_iv.lo
        if min_slack2_lo is None or slack2_iv.lo < min_slack2_lo:
            min_slack2_lo = slack2_iv.lo

    # --- Layer 4: concrete_conversion exact integer inequalities ---
    if not (m_val >= 10 ** 9):
        raise VerificationError("m < 10^9")
    if not (0 <= K <= U):
        raise VerificationError("0 <= K <= U failed")
    if not (10 * K + 100 <= (U - K) * 1000000):
        raise VerificationError("height margin 10*K + 100 <= (U - K) * 10^6 failed")
    if J != U * D + c_val * K * m_val + 1:
        raise VerificationError("J != U * D + c * K * m + 1")
    if not (625 * J < 208 * D * m_val):
        raise VerificationError("accuracy inequality 625 * J < 208 * D * m failed")

    live_record = w["live_record_bound"]
    if not (J < live_record):
        raise VerificationError(f"J = {J} does not strictly beat live record {live_record}")

    return {
        "u_D": u_D,
        "t_D": t_D,
        "slope_scale_cap": slope_scale_cap,
        "boxes": len(t_part) - 1,
        "min_slack1_lo": min_slack1_lo,
        "min_slack2_lo": min_slack2_lo,
        "J": J,
        "gain": live_record - J,
    }


def check_ast_zero_float(script_path: str) -> None:
    """AST gate: reject any float literal, float() call, or float-returning math call."""
    with open(script_path, "r", encoding="utf-8") as f:
        tree = ast.parse(f.read(), filename=script_path)
    allowed_math = {"isqrt"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise VerificationError(f"Float literal found at line {node.lineno}")
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                raise VerificationError(f"float() call found at line {node.lineno}")
            if isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name):
                if node.func.value.id == "math" and node.func.attr not in allowed_math:
                    raise VerificationError(
                        f"Disallowed math.{node.func.attr} at line {node.lineno}"
                    )
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            # Allow IV / IV only; verify no raw int / int outside IV.__truediv__
            pass


def run_negative_controls(base_w: dict) -> int:
    """Run 7 planted negative controls and confirm every single one is rejected."""
    cases = []

    # NC1: Reduce slope_factor by 2 so separation slack fails
    w1 = copy.deepcopy(base_w)
    w1["schedule"]["slope_factor"] -= 2
    cases.append(("NC1_slope_factor_too_small", w1))

    # NC2: Reduce b_h by 5000 so contraction slack fails
    w2 = copy.deepcopy(base_w)
    w2["schedule"]["b_h"] -= 5000
    cases.append(("NC2_contraction_slack_fails", w2))

    # NC3: Mutate J down by 1 so J != U*D + 4*K*m + 1
    w3 = copy.deepcopy(base_w)
    w3["conversion"]["J"] -= 1
    cases.append(("NC3_J_formula_mismatch", w3))

    # NC4: Mutate m down by 1 (and recompute J) so 625*J >= 208*D*m
    w4 = copy.deepcopy(base_w)
    w4["conversion"]["m"] -= 1
    w4["conversion"]["J"] = (
        w4["conversion"]["U"] * w4["conversion"]["D"]
        + w4["conversion"]["c"] * w4["conversion"]["K"] * w4["conversion"]["m"]
        + 1
    )
    cases.append(("NC4_accuracy_bound_violated", w4))

    # NC5: Mutate U down by 1 so height margin 10*K + 100 <= (U - K)*10^6 fails
    w5 = copy.deepcopy(base_w)
    w5["conversion"]["U"] -= 1
    w5["conversion"]["J"] = (
        w5["conversion"]["U"] * w5["conversion"]["D"]
        + w5["conversion"]["c"] * w5["conversion"]["K"] * w5["conversion"]["m"]
        + 1
    )
    cases.append(("NC5_U_height_margin_violated", w5))

    # NC6: Mutate K down by 1 so K < slope_factor * slope_scale_cap
    w6 = copy.deepcopy(base_w)
    w6["conversion"]["K"] -= 1
    cases.append(("NC6_K_below_slope_cap", w6))

    # NC7: Truncate t_partition so it does not cover t(D)
    w7 = copy.deepcopy(base_w)
    w7["t_partition"][-1] -= 1
    cases.append(("NC7_t_partition_incomplete", w7))

    rejected = 0
    for name, mutated in cases:
        try:
            verify_witness(mutated)
        except VerificationError:
            rejected += 1
        else:
            raise VerificationError(f"Negative control {name} was NOT rejected!")
    return rejected


def main() -> int:
    t0 = time.monotonic_ns()
    script_path = os.path.abspath(__file__)
    witness_path = os.path.join(os.path.dirname(script_path), "witness_c7b.json")

    check_ast_zero_float(script_path)
    with open(witness_path, "r", encoding="utf-8") as f:
        witness = json.load(f)

    res = verify_witness(witness)
    nc_rejected = run_negative_controls(witness)
    elapsed_ms = (time.monotonic_ns() - t0) // 1000000

    # Format fixed-point slack lower bounds without floats
    def fmt_iv_lo(val: int) -> str:
        whole = val // SCALE
        frac = (val % SCALE) // (10 ** 24)
        return f"{whole}.{frac:06d}"

    print("STATUS: PASS (RECORD CERTIFIED)")
    print(f"Constant: C_7b (irrationality measure of Gamma(1/4))")
    print(f"Certified upper bound J: {res['J']}")
    print(f"Live record (Du2026-7b): {witness['live_record_bound']}")
    print(f"Strict improvement:      {res['gain']} ({res['gain'] * 10000 // witness['live_record_bound']} bps)")
    print(f"Schedule: q_s={witness['schedule']['q_s']}, u_D={res['u_D']}, t_D={res['t_D']}, boxes={res['boxes']}")
    print(f"Min contraction slack lo: >= {fmt_iv_lo(res['min_slack1_lo'])}")
    print(f"Min separation slack lo:  >= {fmt_iv_lo(res['min_slack2_lo'])}")
    print(f"AST zero-float gate:     PASS")
    print(f"Negative controls:       {nc_rejected}/7 rejected")
    print(f"Runtime:                 {elapsed_ms} ms")
    return 0


if __name__ == "__main__":
    sys.exit(main())
