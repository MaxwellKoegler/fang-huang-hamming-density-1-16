#!/usr/bin/env python3
"""EXACT verification for Theorem M (middle regime), hamming16.  Pure rational arithmetic (fractions.Fraction).

Majorant Phi(u) = u^2 + c0 + sum_{k=1}^6 c_k cos(k w u), w = pi/3, with the rational c below.
 (A) Phi(u) > 0 on [0,3]                                  (=> Phi >= 12 (|u|-3)_+ on R, as in Lemma 0 / Thm S')
 (B) for every count vector n = (n1..n4) of coordinates in the cells
        C1=[3/8,1/2], C2=[1/2,3/4], C3=[3/4,9/10], C4=[9/10,1]
     with the middle-regime constraints, the cell relaxation R(n; m, s) < 3/2 for all cell masses m and pooled
     mass s = 4 - sum m (coordinates <= 3/8 are pooled).  Branch and bound over the mass box, every box certified
     by outward-rounded rational interval arithmetic.
Usage: verify_M.py A            -> check (A)
       verify_M.py B i N        -> check (B) for count vectors with index = i mod N
"""
from fractions import Fraction as Fr
import sys, math

C0 = Fr(-14449, 5000)
C = [Fr(34447, 10000), Fr(-3671, 5000), Fr(1227, 5000), Fr(-803, 10000), Fr(89, 5000), Fr(-11, 10000)]
K = 6
SH = 64
DEN = 1 << SH
def dn(x):
    return Fr((x.numerator << SH) // x.denominator, DEN)
def up(x):
    return -dn(-x)

# ---------------- pi, cos, exp, sqrt enclosures (rational, outward) ----------------
def atan_inv(n, terms):
    s = Fr(0)
    for j in range(terms):
        s += Fr((-1)**j, (2*j+1) * n**(2*j+1))
    nxt = Fr(1, (2*terms+1) * n**(2*terms+1))
    return (s, s + nxt) if terms % 2 == 0 else (s - nxt, s)
a_lo, a_hi = atan_inv(5, 40); b_lo, b_hi = atan_inv(239, 15)
PI_LO = dn(16*a_lo - 4*b_hi); PI_HI = up(16*a_hi - 4*b_lo)
assert Fr(314159265358979, 10**14) < PI_HI and PI_LO < Fr(314159265358980, 10**14) and PI_LO < PI_HI

def cos_pt(z):
    """[lo,hi] enclosing cos(z) for rational 0 <= z <= 8 (Taylor, Lagrange remainder)."""
    assert 0 <= z <= 8
    c = Fr(0); t = Fr(1); j = 0
    while True:
        if j % 4 == 0: c += t
        elif j % 4 == 2: c -= t
        t = t * z / (j + 1); j += 1
        if j % 2 == 0 and j > 2*z + 2 and t < Fr(1, 1 << 70):
            break
    R = 2 * t  # |remainder| <= z^j/j! * (geometric factor <= 2 since j > 2z)
    return dn(c - R), up(c + R)

GRID = 1 << 14
_cos_cache = {}
def cos_grid(g):
    """enclosure of cos(g/GRID), cached."""
    v = _cos_cache.get(g)
    if v is None:
        v = cos_pt(Fr(g, GRID)); _cos_cache[g] = v
    return v

def abs_cos_range(x1, x2):
    """rigorous [lo, hi] for |cos x| over x in [x1, x2], 0 <= x1 <= x2 <= 8 (rationals).
    The interval is first widened outward to the grid (1/GRID)Z (a superset range is still a valid enclosure).
    |cos| is monotone between consecutive multiples of pi/2; extremes only at endpoints or at those points."""
    assert 0 <= x1 <= x2
    g1 = (x1.numerator * GRID) // x1.denominator
    g2 = -((-x2.numerator * GRID) // x2.denominator)
    x1 = Fr(g1, GRID); x2 = Fr(g2, GRID)
    c1 = cos_grid(g1); c2 = cos_grid(g2)
    def absr(c):
        lo, hi = c
        if lo >= 0: return lo, hi
        if hi <= 0: return -hi, -lo
        return Fr(0), max(-lo, hi)
    A1 = absr(c1); A2 = absr(c2)
    lo = min(A1[0], A2[0]); hi = max(A1[1], A2[1])
    # does [x1,x2] possibly contain j*pi (|cos|=1) or (j+1/2)pi (|cos|=0)?
    for j in range(0, 4):
        # j*pi in [j*PI_LO, j*PI_HI]
        if j*PI_LO <= x2 and j*PI_HI >= x1: hi = Fr(1)
        hl, hh = (2*j+1)*PI_LO/2, (2*j+1)*PI_HI/2
        if hl <= x2 and hh >= x1: lo = Fr(0)
    return lo, min(hi, Fr(1))

def exp_neg_up(x):
    """upper bound of e^{-x}, x >= 0 rational."""
    if x <= 0: return Fr(1)
    s = Fr(0); t = Fr(1)
    for j in range(200):
        s += t; t = t * x / (j + 1)
        if j > 2*x and t < Fr(1, 1 << 70): break
    return up(1 / s)

def sqrt_lo(b):
    if b <= 0: return Fr(0)
    P = 40
    v = (b.numerator << (2*P)) // b.denominator
    return Fr(math.isqrt(v), 1 << P)
def sqrt_hi(b):
    if b <= 0: return Fr(0)
    r = sqrt_lo(b) + Fr(1, 1 << 40)
    assert r*r >= b
    return r

def pow_up(x, n):  # x >= 0 upper
    r = Fr(1)
    for _ in range(n): r = up(r * x)
    return r
def pow_dn(x, n):
    r = Fr(1)
    for _ in range(n): r = dn(r * x)
    return r

# ---------------- (A) Phi > 0 on [0,3] ----------------
def cos_pt_I(z_lo, z_hi):
    """enclosure of cos over a tiny interval [z_lo,z_hi] (Lipschitz 1)."""
    lo, hi = cos_pt(z_lo)
    return lo - (z_hi - z_lo), hi + (z_hi - z_lo)
def sin_pt(z):
    assert 0 <= z <= 8
    s = Fr(0); t = Fr(1); j = 0
    while True:
        if j % 4 == 1: s += t
        elif j % 4 == 3: s -= t
        t = t * z / (j + 1); j += 1
        if j % 2 == 0 and j > 2*z + 2 and t < Fr(1, 1 << 70): break
    return dn(s - 2*t), up(s + 2*t)

def imul(a, b):
    p = [a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1]]
    return dn(min(p)), up(max(p))
def iadd(a, b): return dn(a[0]+b[0]), up(a[1]+b[1])
def isub(a, b): return dn(a[0]-b[1]), up(a[1]-b[0])
def iscal(c, a):
    return (dn(c*a[0]), up(c*a[1])) if c >= 0 else (dn(c*a[1]), up(c*a[0]))

def phi_dphi(u):
    x_lo = PI_LO*u/3; x_hi = PI_HI*u/3
    c1 = cos_pt_I(x_lo, x_hi)
    s_lo, s_hi = sin_pt(x_lo); s1 = (s_lo - (x_hi-x_lo), s_hi + (x_hi-x_lo))
    cs = [(Fr(1), Fr(1)), c1]; ss = [(Fr(0), Fr(0)), s1]
    two_c1 = iscal(Fr(2), c1)
    for k in range(2, K+1):
        cs.append(isub(imul(two_c1, cs[k-1]), cs[k-2]))
        ss.append(isub(imul(two_c1, ss[k-1]), ss[k-2]))
    phi = (u*u + C0, u*u + C0); dphi = (2*u, 2*u)
    for k in range(1, K+1):
        phi = iadd(phi, iscal(C[k-1], cs[k]))
        kw = (PI_LO*k/3, PI_HI*k/3)
        dphi = isub(dphi, iscal(C[k-1], imul(kw, ss[k])))
    return phi, dphi

def check_A():
    M2 = up(2 + sum(abs(C[k-1])*k*k for k in range(1, K+1)) * PI_HI**2 / 9)
    stack = [(Fr(0), Fr(3))]; nb = 0; mn = None
    while stack:
        l, r = stack.pop(); nb += 1
        m = (l + r)/2; h = (r - l)/2
        phi, dphi = phi_dphi(m)
        lb = phi[0] - max(abs(dphi[0]), abs(dphi[1]))*h - M2*h*h/2
        if lb > 0:
            mn = lb if mn is None else min(mn, lb)
        else:
            if h < Fr(1, 10**8): return False, (l, r), nb
            stack += [(l, m), (m, r)]
    return True, mn, nb

# ---------------- (B) cell relaxation branch and bound ----------------
TAU = Fr(3, 8)
CELLS = [(Fr(3, 8), Fr(1, 2)), (Fr(1, 2), Fr(3, 4)), (Fr(3, 4), Fr(9, 10)), (Fr(9, 10), Fr(1))]
NC = 4
BIG = (1, 2, 3)        # cells whose coordinates are > 1/2 (C2 includes 1/2 itself only as a limit; see proof)
LO2 = [lo*lo for lo, hi in CELLS]; HI2 = [hi*hi for lo, hi in CELLS]
TOP4 = Fr(23, 6)

# sign of cos(k w a) on the interior of each cell: cos(k pi a/3); zeros of cos(k pi a / 3) at a = 3(2j+1)/(2k)
def cell_sign(k, j):
    lo, hi = CELLS[j]
    # no zero strictly inside (asserted), so evaluate at the midpoint
    for jj in range(0, 6):
        z = Fr(3*(2*jj+1), 2*k)
        assert not (lo < z < hi), (k, j, z)
    mid = (lo + hi)/2
    xl, xh = PI_LO*k*mid/3, PI_HI*k*mid/3
    cl, ch = cos_pt(xl)
    cl -= (xh - xl); ch += (xh - xl)
    assert cl > 0 or ch < 0
    return 1 if cl > 0 else -1
SGN = [[cell_sign(k, j) for j in range(NC)] for k in range(1, K+1)]
# pooled coordinates a <= 3/8: k w a <= k pi/8 <= pi/2 for k <= 4 -> cos >= 0.
# |cos 5th| <= e^{-9 th^2/2}, |cos 6th| <= e^{-2 th^2} for 0 <= th <= pi/8 (proof in RESULT.md)
MU = {5: Fr(9, 2), 6: Fr(2)}

def xr(k, a1, a2):
    """x-range k*w*[a1,a2] outward."""
    return dn(PI_LO*k*a1/3), up(PI_HI*k*a2/3)

# endpoint |cos| values per (k, cell)
END = {}
for k in range(1, K+1):
    for j in range(NC):
        lo, hi = CELLS[j]
        END[(k, j)] = (abs_cos_range(*xr(k, lo, lo)), abs_cos_range(*xr(k, hi, hi)))

def cell_UL(k, j, n, mlo, mhi):
    """upper bound of max, lower bound of min, of prod_{i in cell} |cos(k w a_i)| over configurations of n
    coordinates in cell j with total mass in [mlo, mhi]."""
    lo, hi = CELLS[j]
    # U: Jensen (log|cos(k w sqrt b)| concave in b on the cell): prod <= |cos(k w sqrt(m/n))|^n
    a1 = max(lo, sqrt_lo(mlo/n)); a2 = min(hi, sqrt_hi(mhi/n))
    if a1 > a2: a1 = a2
    U = pow_up(abs_cos_range(*xr(k, a1, a2))[1], n)
    # L: concave sum minimised at a vertex: p coords at lo^2, q=n-1-p at hi^2, one free b in [lo^2,hi^2]
    (elo, _), (ehi, _) = END[(k, j)]
    L = None
    for p in range(n):
        q = n - 1 - p
        f1 = max(LO2[j], mlo - p*LO2[j] - q*HI2[j]); f2 = min(HI2[j], mhi - p*LO2[j] - q*HI2[j])
        if f1 > f2: continue
        b1 = max(lo, sqrt_lo(f1)); b2 = min(hi, sqrt_hi(f2))
        if b1 > b2: b1 = b2
        v = dn(pow_dn(elo, p) * pow_dn(ehi, q) * abs_cos_range(*xr(k, b1, b2))[0])
        L = v if L is None else min(L, v)
    if L is None: L = Fr(0)   # (cannot happen for a feasible box; 0 is a valid lower bound anyway)
    return U, L

W2_LO = PI_LO*PI_LO/9
def pool_UL(k, slo, shi):
    """returns (U, L, sign_known) for the pooled product over coordinates <= 3/8 with mass s in [slo, shi]."""
    if shi == 0: return Fr(1), Fr(1), True
    if k <= 4:
        U = exp_neg_up(dn(k*k*W2_LO*slo/2))
        q = int(shi // (TAU*TAU)); r = shi - q*TAU*TAU
        ct = abs_cos_range(*xr(k, TAU, TAU))[0]
        L = dn(pow_dn(ct, q) * abs_cos_range(*xr(k, sqrt_lo(r), sqrt_hi(r)))[0]) if True else None
        return U, L, True
    return exp_neg_up(dn(MU[k]*W2_LO*slo)), Fr(0), False

def R_upper(n, mlo, mhi):
    slo = max(Fr(0), 4 - sum(mhi)); shi = 4 - sum(mlo)
    tot = 4 + C0
    for k in range(1, K+1):
        sg = 1; U = Fr(1); L = Fr(1)
        for j in range(NC):
            if n[j] == 0: continue
            u, l = cell_UL(k, j, n[j], mlo[j], mhi[j])
            U = up(U*u); L = dn(L*l)
            if n[j] % 2 == 1 and SGN[k-1][j] < 0: sg = -sg
        pu, pl, known = pool_UL(k, slo, shi)
        U = up(U*pu); L = dn(L*pl)
        ck = C[k-1]
        if not known: tot += abs(ck)*U
        elif ck*sg > 0: tot += ck*sg*U
        else: tot += ck*sg*L
        tot = up(tot)
    return tot

def count_vectors():
    out = []
    maxn = [int(4 // LO2[j]) for j in range(NC)]
    def rec(j, cur, used):
        if j == NC:
            if sum(min(cur[i]*HI2[i], Fr(4)) for i in BIG) >= Fr(3, 2): out.append(tuple(cur))
            return
        for x in range(maxn[j]+1):
            if used + x*LO2[j] > 4: break
            rec(j+1, cur+[x], used + x*LO2[j])
    rec(0, [], Fr(0))
    return out

def feasible(n, mlo, mhi):
    if sum(mlo) > 4: return False
    if sum(mhi[j] for j in BIG) < Fr(3, 2): return False
    return True

def verify_vector(n, maxdepth=40):
    mlo = [n[j]*LO2[j] for j in range(NC)]
    mhi = [min(n[j]*HI2[j], Fr(4)) for j in range(NC)]
    if n[3] >= 4: mhi[3] = min(mhi[3], TOP4)     # n4 = 4: the top four coordinates are the C4 ones
    stack = [(mlo, mhi, 0)]; nb = 0; worst = None
    while stack:
        lo_, hi_, d = stack.pop()
        if not feasible(n, lo_, hi_): continue
        nb += 1
        v = R_upper(n, lo_, hi_)
        if v < Fr(3, 2):
            worst = v if worst is None else max(worst, v); continue
        if d >= maxdepth: return False, (lo_, hi_, float(v)), nb
        # split widest coordinate
        j = max(range(NC), key=lambda i: hi_[i] - lo_[i])
        mid = dn((lo_[j] + hi_[j])/2)
        l1 = list(lo_); h1 = list(hi_); h1[j] = mid
        l2 = list(lo_); l2[j] = mid
        stack.append((l1, h1, d+1)); stack.append((l2, list(hi_), d+1))
    return True, worst, nb

if __name__ == "__main__":
    if sys.argv[1] == "A":
        ok, info, nb = check_A()
        print("(A) Phi > 0 on [0,3]:", ok, "boxes", nb, "min lower bound", float(info) if ok else info)
        sys.exit(0 if ok else 1)
    i, N = int(sys.argv[2]), int(sys.argv[3])
    vecs = count_vectors()
    print("count vectors total:", len(vecs), " signs:", SGN, flush=True)
    allok = True; tot = 0; gw = Fr(0)
    for idx, n in enumerate(vecs):
        if idx % N != i: continue
        ok, info, nb = verify_vector(n)
        tot += nb
        if not ok:
            allok = False; print("FAIL", n, info, flush=True)
        elif info is not None:
            gw = max(gw, info)
    print("chunk", i, "of", N, "ok" if allok else "FAILED", "boxes", tot, "max certified box bound", float(gw), flush=True)
    sys.exit(0 if allok else 1)
