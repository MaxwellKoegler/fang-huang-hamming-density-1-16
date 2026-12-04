#!/usr/bin/env python3
"""INDEPENDENT second check of Theorem M (written separately from verify_M.py).
(A) Phi > 0 on [0,3] for the K=6 coefficients: Chebyshev variable y = cos(pi u/3), exact rational polynomial
    minimisation with derivative-sign tests (cos enclosures from mpmath.iv, endpoints converted exactly).
(B) cell relaxation < 3/2 on the middle regime: all arithmetic in mpmath.iv (rigorous directed rounding),
    |cos| ranges taken directly from iv.cos over the whole x-interval (no grid, no monotonicity argument),
    branch and bound bisecting the widest occupied mass coordinate (midpoint, exact rationals).
Usage: check_M_indep.py A | check_M_indep.py B i N"""
from fractions import Fraction as Fr
import sys
import mpmath
from mpmath import iv
iv.dps = 30

c0 = Fr(-14449, 5000)
c = {1: Fr(34447, 10000), 2: Fr(-3671, 5000), 3: Fr(1227, 5000), 4: Fr(-803, 10000), 5: Fr(89, 5000), 6: Fr(-11, 10000)}
K = 6

def to_fr(m):
    man, exp = mpmath.mpf(m).man_exp
    return Fr(int(man)) * (Fr(2)**int(exp)) if exp >= 0 else Fr(int(man), 2**(-int(exp)))
def ivq(q):  # exact rational -> enclosing interval
    return iv.mpf(q.numerator) / q.denominator

# ---------------- (A) ----------------
T = [[1], [0, 1]]
for k in range(2, K+1):
    a = [0] + [2*x for x in T[k-1]]
    b = T[k-2] + [0]*(len(a) - len(T[k-2]))
    T.append([a[i] - b[i] for i in range(len(a))])
P = [Fr(0)]*(K+1)
P[0] += c0
for k in range(1, K+1):
    for i, v in enumerate(T[k]): P[i] += c[k]*v
dP = [i*P[i] for i in range(1, K+1)]
def ev(poly, y):
    r = Fr(0)
    for co in reversed(poly): r = r*y + co
    return r
def ev_int(poly, lo, hi):
    rl = rh = Fr(0)
    for co in reversed(poly):
        cands = [rl*lo, rl*hi, rh*lo, rh*hi]
        rl, rh = min(cands) + co, max(cands) + co
    return rl, rh
def cos_enc(u):
    v = iv.cos(iv.pi * ivq(u) / 3)
    return to_fr(v.a), to_fr(v.b)
def minP(yl, yh, depth=0):
    dl, dh = ev_int(dP, yl, yh)
    if dl >= 0: return ev(P, yl)
    if dh <= 0: return ev(P, yh)
    if depth > 40: return None
    m = (yl + yh)/2
    a = minP(yl, m, depth+1); b = minP(m, yh, depth+1)
    return None if a is None or b is None else min(a, b)
def checkA(N0=600):
    cells = [(Fr(3*j, N0), Fr(3*(j+1), N0)) for j in range(N0)]
    n = 0; worst = None
    while cells:
        ul, ur = cells.pop(); n += 1
        yl = cos_enc(ur)[0]; yh = cos_enc(ul)[1]
        mp_ = minP(yl, yh)
        if mp_ is not None:
            lb = ul*ul + mp_
            if lb > 0:
                worst = lb if worst is None else min(worst, lb); continue
        if ur - ul < Fr(1, 10**8): return False, (ul, ur), n
        m = (ul + ur)/2; cells += [(ul, m), (m, ur)]
    return True, worst, n

# ---------------- (B) ----------------
W = iv.pi / 3
EDGES = [Fr(3, 8), Fr(1, 2), Fr(3, 4), Fr(9, 10), Fr(1)]   # cells (e_j, e_{j+1}], j=0..3; pooled: a <= 3/8
def abscos(x):
    """rigorous range of |cos| over the interval x (iv)."""
    y = iv.cos(x)
    a, b = y.a, y.b
    if a >= 0: return iv.mpf([a, b])
    if b <= 0: return iv.mpf([-b, -a])
    return iv.mpf([0, max(-a, b)])
def sgn_cell(k, j):
    lo, hi = EDGES[j], EDGES[j+1]
    # zeros of cos(k pi a/3) are a = 3(2t+1)/(2k): must not lie strictly inside
    for t in range(6):
        z = Fr(3*(2*t+1), 2*k); assert not (lo < z < hi)
    y = iv.cos(k*W*ivq((lo+hi)/2)); assert y.a > 0 or y.b < 0
    return 1 if y.a > 0 else -1
SG = {(k, j): sgn_cell(k, j) for k in range(1, K+1) for j in range(4)}

def cellUL(k, j, n, m):
    lo, hi = ivq(EDGES[j]), ivq(EDGES[j+1])
    lo2, hi2 = lo*lo, hi*hi
    # Jensen: max prod = |cos(k w sqrt(m/n))|^n, m in box m (iv); clip sqrt(m/n) to the cell
    bb = m / n
    bl = max(bb.a, lo2.a); bh = min(bb.b, hi2.b)
    if bl > bh: bl = bh
    a = iv.sqrt(iv.mpf([bl, bh]))
    U = abscos(k*W*a)**n
    # vertex lower bound
    clo = abscos(k*W*lo); chi = abscos(k*W*hi)
    Lmin = None
    for p in range(n):
        q = n - 1 - p
        f = m - p*lo2 - q*hi2
        fl = max(f.a, lo2.a); fh = min(f.b, hi2.b)
        if fl > fh: continue
        v = (clo**p) * (chi**q) * abscos(k*W*iv.sqrt(iv.mpf([fl, fh])))
        Lmin = v.a if Lmin is None else min(Lmin, v.a)
    if Lmin is None: Lmin = mpmath.mpf(0)
    return U.b, Lmin

TAU = iv.mpf(3)/8
def poolUL(k, s):
    if s.b == 0: return mpmath.mpf(1), mpmath.mpf(1), True
    sl = max(s.a, 0)
    if k <= 4:
        U = iv.exp(-(k*W)**2 * sl / 2).b
        shf = to_fr(s.b)                       # exact rational upper end of s
        qn = int(shf // Fr(9, 64)); rf = shf - qn*Fr(9, 64)   # exact: 0 <= rf < 9/64
        rl, rh = ivq(rf).a, ivq(rf).b
        L = (abscos(k*W*TAU)**qn * abscos(k*W*iv.sqrt(iv.mpf([rl, rh])))).a
        return U, L, True
    mu = {5: iv.mpf(9)/2, 6: iv.mpf(2)}[k]
    return iv.exp(-mu * W**2 * sl).b, mpmath.mpf(0), False

def Rup(n, box):
    msum = iv.mpf(0)
    for j in range(4):
        if n[j]: msum += iv.mpf([box[j][0], box[j][1]])
    s = 4 - msum
    if s.b < 0: return None
    s = iv.mpf([max(s.a, 0), s.b])
    tot = 4 + ivq(c0)
    for k in range(1, K+1):
        U = iv.mpf(1); L = iv.mpf(1); sg = 1
        for j in range(4):
            if n[j] == 0: continue
            u, l = cellUL(k, j, n[j], iv.mpf([box[j][0], box[j][1]]))
            U = U * u; L = L * l
            if n[j] % 2 and SG[(k, j)] < 0: sg = -sg
        pu, pl, known = poolUL(k, s)
        U = (U * pu).b; L = (L * pl).a
        ck = ivq(c[k])
        if not known: tot += ivq(abs(c[k])) * U
        elif c[k]*sg > 0: tot += ck*sg*U
        else: tot += ck*sg*L
    return tot.b

def vectors():
    lo2 = [e*e for e in EDGES[:4]]; hi2 = [e*e for e in EDGES[1:]]
    out = []
    for n4 in range(0, 5):
        for n3 in range(0, 8):
            for n2 in range(0, 17):
                for n1 in range(0, 29):
                    n = (n1, n2, n3, n4)
                    if sum(n[j]*lo2[j] for j in range(4)) > 4: continue
                    if sum(min(n[j]*hi2[j], Fr(4)) for j in (1, 2, 3)) < Fr(3, 2): continue
                    out.append(n)
    return out

def check_vec(n, maxdepth=60):
    lo2 = [e*e for e in EDGES[:4]]; hi2 = [e*e for e in EDGES[1:]]
    box = [(n[j]*lo2[j], min(n[j]*hi2[j], Fr(4))) for j in range(4)]
    if n[3] == 4: box[3] = (box[3][0], min(box[3][1], Fr(23, 6)))
    occ = [j for j in range(4) if n[j]]
    stack = [(box, 0)]; nb = 0; worst = Fr(0)
    while stack:
        b, d = stack.pop()
        if sum(b[j][0] for j in range(4)) > 4: continue
        if sum(b[j][1] for j in (1, 2, 3)) < Fr(3, 2): continue
        nb += 1
        v = Rup(n, [(ivq(x).a, ivq(y).b) for x, y in b])
        if v is not None:
            vf = to_fr(v)
            if vf < Fr(3, 2):
                worst = max(worst, vf); continue
        if d >= maxdepth: return False, b, nb
        j = max(occ, key=lambda i: b[i][1] - b[i][0])   # widest occupied mass coordinate
        mid = (b[j][0] + b[j][1])/2
        b1 = list(b); b1[j] = (b[j][0], mid); b2 = list(b); b2[j] = (mid, b[j][1])
        stack += [(b1, d+1), (b2, d+1)]
    return True, worst, nb

if __name__ == "__main__":
    if sys.argv[1] == "A":
        ok, w, nc = checkA()
        print("indep (A) Phi>0 on [0,3]:", ok, "cells", nc, "min lb", float(w) if ok else w)
        sys.exit(0 if ok else 1)
    i, N = int(sys.argv[2]), int(sys.argv[3])
    V = vectors()
    print("indep count vectors:", len(V), flush=True)
    ok = True; nbt = 0; gw = Fr(0)
    for idx, n in enumerate(V):
        if idx % N != i: continue
        r, w, nb = check_vec(n); nbt += nb
        if not r: ok = False; print("FAIL", n, w, flush=True)
        else: gw = max(gw, w)
    print("indep chunk", i, "of", N, "ok" if ok else "FAILED", "boxes", nbt, "max box bound", float(gw), flush=True)
    sys.exit(0 if ok else 1)
