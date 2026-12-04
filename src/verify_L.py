#!/usr/bin/env python3
"""EXACT check for Theorem L: Q(1/6) < 1/2 where
Q(s) = 5 e^{-r^2/(2s)}/r + 3 e^{-(1+2r)^2/(2s)}/(1+2r) + (8/3) e^{-9/(2s)},  r = sqrt(1-s).
At s=1/6: r^2/(2s) = 5/2. Uses rational lower bound r_lo <= sqrt(5/6) and e^{-x} <= 1/sum_{j<=N} x^j/j!."""
from fractions import Fraction as Fr
def exp_neg_up(x):
    s = Fr(0); t = Fr(1)
    for j in range(80): s += t; t = t*x/(j+1)
    return 1/s
r_lo = Fr(9128, 10000); assert r_lo**2 <= Fr(5, 6)           # sqrt(5/6) = 0.91287...
s = Fr(1, 6)
t1 = 5*exp_neg_up(Fr(5, 2))/r_lo
t2 = 3*exp_neg_up((1+2*r_lo)**2/(2*s))/(1+2*r_lo)
t3 = Fr(8, 3)*exp_neg_up(9/(2*s))
Q = t1 + t2 + t3
print("Q(1/6) <=", float(Q), " < 1/2:", Q < Fr(1, 2))
