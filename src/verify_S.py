#!/usr/bin/env python3
"""EXACT verification for Theorem S' (hamming16). Pure rational arithmetic (fractions.Fraction), no floats.

Checks, for Phi(u) = u^2 + c0 + sum_{k=1}^5 c_k cos(k pi u/3) with the rational coefficients below:
  (A) Phi(u) > 0 for all u in [0,3]   (rigorous adaptive subdivision with a 2nd-order remainder bound);
  (B) 4 + c0 + sum_k |c_k| H_k < 3/2, where H_k are rigorous upper bounds for
      H_1 = exp(-2pi^2/9), H_2 = H_4 = exp(-5pi^2/9), H_3 = exp(-5pi^2/4), H_5 = exp(-5pi^2/36).
All transcendental quantities are enclosed in rational intervals [lo, hi] with outward rounding.
"""
from fractions import Fraction as Fr
import sys

C0 = Fr(-5823, 2000)
C = [Fr(1399, 400), Fr(-1973, 2500), Fr(2969, 10000), Fr(-153, 1250), Fr(3, 80)]   # c_1..c_5
DEN = 2**120

def dn(x):  # round down to grid 1/DEN
    return Fr((x.numerator * DEN) // x.denominator, DEN)
def up(x):
    return -dn(-x)

class I:
    __slots__ = ("lo", "hi")
    def __init__(s, lo, hi=None):
        if hi is None: hi = lo
        assert lo <= hi
        s.lo, s.hi = dn(Fr(lo)), up(Fr(hi))
    def __add__(s, o):
        o = o if isinstance(o, I) else I(o); return I(s.lo + o.lo, s.hi + o.hi)
    __radd__ = __add__
    def __neg__(s): return I(-s.hi, -s.lo)
    def __sub__(s, o):
        o = o if isinstance(o, I) else I(o); return s + (-o)
    def __rsub__(s, o): return I(o) - s
    def __mul__(s, o):
        o = o if isinstance(o, I) else I(o)
        p = [s.lo*o.lo, s.lo*o.hi, s.hi*o.lo, s.hi*o.hi]; return I(min(p), max(p))
    __rmul__ = __mul__
    def mag(s): return max(abs(s.lo), abs(s.hi))

# ---- pi via Machin: pi = 16 atan(1/5) - 4 atan(1/239); alternating series give brackets
def atan_inv(n, terms):
    # atan(1/n) = sum_{j>=0} (-1)^j / ((2j+1) n^(2j+1)); partial sums alternate around the limit
    s = Fr(0); lo = hi = None
    for j in range(terms):
        s += Fr((-1)**j, (2*j+1) * n**(2*j+1))
    nxt = Fr(1, (2*terms+1) * n**(2*terms+1))
    return (s, s + nxt) if terms % 2 == 0 else (s - nxt, s)  # next term has sign (-1)^terms
def pi_interval():
    a_lo, a_hi = atan_inv(5, 40); b_lo, b_hi = atan_inv(239, 15)
    return I(16*a_lo - 4*b_hi, 16*a_hi - 4*b_lo)
PI = pi_interval()
assert PI.lo < Fr(314159265358979, 10**14) + Fr(1, 10**13) and PI.hi > Fr(314159265358979, 10**14)
assert PI.hi - PI.lo < Fr(1, 10**30)

def cos_sin_point(z):
    """enclosures of cos z, sin z for rational z with 0 <= z <= 4 (Taylor with Lagrange remainder)."""
    assert 0 <= z <= 4
    N = 40
    c = Fr(0); s = Fr(0); t = Fr(1)  # t = z^j / j!
    for j in range(2*N + 2):
        if j % 4 == 0: c += t
        elif j % 4 == 1: s += t
        elif j % 4 == 2: c -= t
        else: s -= t
        t = t * z / (j + 1)
    # remaining terms bounded by z^(2N+2)/(2N+2)! = t (current) times geometric factor <= 2
    R = 2 * t
    return I(c - R, c + R), I(s - R, s + R)

def cos_sin_interval(Z):
    """enclosure of cos, sin over the interval Z (subset [0,4]); Z is very narrow here (from pi uncertainty),
    so use value at Z.lo plus Lipschitz-1 slack of width (Z.hi - Z.lo)."""
    c, s = cos_sin_point(Z.lo); w = Z.hi - Z.lo
    return I(c.lo - w, c.hi + w), I(s.lo - w, s.hi + w)

def trig_multi(u):
    """for rational u in [0,3]: enclosures of cos(k pi u/3), sin(k pi u/3), k=1..5 via Chebyshev recursions."""
    X = PI * Fr(u) * Fr(1, 3)          # x = pi u / 3 in [0, pi] (pi <= 3.1416 < 4 ok)
    assert X.hi <= 4
    c1, s1 = cos_sin_interval(X)
    cs = [I(1), c1]; ss = [I(0), s1]
    for k in range(2, 6):
        cs.append(2 * c1 * cs[k-1] - cs[k-2])
        ss.append(2 * c1 * ss[k-1] - ss[k-2])
    return cs, ss

def phi_and_dphi(u):
    cs, ss = trig_multi(u)
    phi = I(Fr(u)**2) + C0
    dphi = I(2 * Fr(u))
    for k in range(1, 6):
        phi = phi + C[k-1] * cs[k]
        dphi = dphi - C[k-1] * (PI * Fr(k, 3)) * ss[k]
    return phi, dphi

# global bound on |Phi''| = |2 - sum c_k (k pi/3)^2 cos(...)| <= 2 + sum |c_k| k^2 pi^2/9
M2 = up(2 + sum(abs(C[k-1]) * k * k for k in range(1, 6)) * PI.hi**2 / 9)

def check_positive():
    stack = [(Fr(0), Fr(3))]; nboxes = 0; minlb = None
    while stack:
        l, r = stack.pop(); nboxes += 1
        m = (l + r) / 2; h = (r - l) / 2
        phi, dphi = phi_and_dphi(m)
        lb = phi.lo - dphi.mag() * h - M2 * h * h / 2
        if lb > 0:
            minlb = lb if minlb is None else min(minlb, lb)
        else:
            if h < Fr(1, 10**9):
                return False, (l, r, lb), nboxes
            stack += [(l, m), (m, r)]
    return True, minlb, nboxes

def exp_neg_upper(x_lo):
    """rigorous upper bound for exp(-x) for x >= x_lo > 0: 1 / (sum_{j<=N} x_lo^j/j!)."""
    s = Fr(0); t = Fr(1)
    for j in range(60):
        s += t; t = t * x_lo / (j + 1)
    return up(1 / s)

if __name__ == "__main__":
    ok, info, nb = check_positive()
    print("(A) Phi > 0 on [0,3]:", ok, " boxes:", nb, " min certified lower bound:", float(info) if ok else info)
    pi2_lo = PI.lo**2
    H = {1: exp_neg_upper(2*pi2_lo/9), 2: exp_neg_upper(5*pi2_lo/9), 3: exp_neg_upper(5*pi2_lo/4),
         4: exp_neg_upper(5*pi2_lo/9), 5: exp_neg_upper(5*pi2_lo/36)}
    bound = 4 + C0 + sum(abs(C[k-1]) * H[k] for k in range(1, 6))
    print("(B) 4 + c0 + sum |c_k| H_k =", bound, "~", float(bound), " < 3/2:", bound < Fr(3, 2))
    print("    => E(|X|-3)_+ <= bound/12 <=", float(bound / 12), "(rational upper bound:", up(bound/12) , ")")
    print("    c_1>0 check (needed for using upper bound H_1 only):", C[0] > 0)
    sys.exit(0 if (ok and bound < Fr(3, 2)) else 1)
