#!/usr/bin/env python3
"""INDEPENDENT second check of the Theorem S' certificate (written separately from verify_S.py).
Method: x = pi u/3, y = cos x;  Phi = u^2 + P(y), P(y) = c0 + sum c_k T_k(y) (Chebyshev, exact rational coeffs).
cos enclosures from mpmath.iv (rigorous directed-rounding interval arithmetic; endpoints are dyadic rationals,
converted EXACTLY to Fractions). On a u-cell [ul,ur]: Phi >= ul^2 + min_{y in Ycell} P(y), where the min over a
rational y-interval is bounded exactly: if the exact-rational interval enclosure of P' has constant sign, the min
is at an endpoint (exact rational evaluation); else bisect the u-cell. Also recomputes the exponential bound."""
from fractions import Fraction as Fr
import mpmath
from mpmath import iv
iv.dps = 60

c0 = Fr(-5823, 2000)
c = {1: Fr(1399, 400), 2: Fr(-1973, 2500), 3: Fr(2969, 10000), 4: Fr(-153, 1250), 5: Fr(3, 80)}

# Chebyshev T_k as coefficient lists (low->high), exact integers
T = [[1], [0, 1]]
for k in range(2, 6):
    a = [0] + [2*x for x in T[k-1]]
    b = T[k-2] + [0]*(len(a) - len(T[k-2]))
    T.append([a[i] - b[i] for i in range(len(a))])
P = [Fr(0)]*6
P[0] += c0
for k in range(1, 6):
    for i, v in enumerate(T[k]): P[i] += c[k]*v
dP = [i*P[i] for i in range(1, 6)]

def ev(poly, y):
    r = Fr(0)
    for co in reversed(poly): r = r*y + co
    return r
def ev_int(poly, lo, hi):
    # naive interval Horner over [lo,hi] (exact rationals)
    rl = rh = Fr(0)
    for co in reversed(poly):
        cands = [rl*lo, rl*hi, rh*lo, rh*hi]
        rl, rh = min(cands) + co, max(cands) + co
    return rl, rh

def to_fr(m):  # exact conversion of an mpf endpoint
    man, exp = mpmath.mpf(m).man_exp
    return Fr(int(man)) * (Fr(2)**int(exp)) if exp >= 0 else Fr(int(man), 2**(-int(exp)))

def cos_enc(u):
    v = iv.cos(iv.pi * iv.mpf(str(u.numerator)) / iv.mpf(str(u.denominator)) / 3)
    return to_fr(v.a), to_fr(v.b)

def minP(yl, yh, depth=0):
    dl, dh = ev_int(dP, yl, yh)
    if dl >= 0: return ev(P, yl)
    if dh <= 0: return ev(P, yh)
    if depth > 40: return None
    m = (yl + yh)/2
    a = minP(yl, m, depth+1); b = minP(m, yh, depth+1)
    return None if a is None or b is None else min(a, b)

def check(N0=400):
    cells = [(Fr(3*j, N0), Fr(3*(j+1), N0)) for j in range(N0)]
    n = 0; worst = None
    while cells:
        ul, ur = cells.pop(); n += 1
        yl = cos_enc(ur)[0]; yh = cos_enc(ul)[1]     # cos decreasing on [0, pi]
        mp_ = minP(yl, yh)
        if mp_ is not None:
            lb = ul*ul + mp_
            if lb > 0:
                worst = lb if worst is None else min(worst, lb); continue
        if ur - ul < Fr(1, 10**8): return False, (ul, ur), n
        m = (ul + ur)/2; cells += [(ul, m), (m, ur)]
    return True, worst, n

if __name__ == "__main__":
    ok, w, n = check()
    print("indep (A) Phi>0 on [0,3]:", ok, "cells", n, "min lb", float(w) if ok else w)
    pi2 = iv.pi**2
    H = [None, iv.exp(-2*pi2/9), iv.exp(-5*pi2/9), iv.exp(-5*pi2/4), iv.exp(-5*pi2/9), iv.exp(-5*pi2/36)]
    B = 4 + c0 + sum(abs(c[k]) * to_fr(H[k].b) for k in range(1, 6))
    print("indep (B) bound", float(B), "< 3/2:", B < Fr(3, 2))
