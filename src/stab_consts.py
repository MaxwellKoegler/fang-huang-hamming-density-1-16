# Exact rational checks of the numerical constants in the density-1/8 stability theorem (Section 9).
from fractions import Fraction as Fr
PI_HI = Fr(314160, 100000); SQ2_HI = Fr(141422, 100000)
assert SQ2_HI**2 > 2
# e^{-x} <= 1/sum_{j<30} x^j/j! for x>0 (omitted terms positive); x = 3 pi^2/8 >= 3*3.14159^2/8
x = 3*Fr(314159, 100000)**2/8
from math import factorial
ub = 1/sum(x**j/factorial(j) for j in range(30))
caseB = Fr(1, 2) - 12*ub
assert caseB > Fr(2, 10), float(caseB)
gamma = 1 - 2*SQ2_HI/3          # lower bound for 1 - 2 sqrt2/3
den = 24*PI_HI
# 1 - e^{-2D} >= 2D - 2D^2 >= (198/100) D for 0 <= D <= 1/100
lin = gamma*Fr(198, 100)/den
assert lin > Fr(1, 667), float(lin)
assert min(caseB/den, lin) >= Fr(1, 667) or caseB/den >= Fr(1, 667)
# D >= 1/100: 1 - e^{-2D} >= 1 - e^{-1/50} >= 1/50 - 1/5000 (alternating series)
const = gamma*(Fr(1, 50) - Fr(1, 5000))/den
assert const > Fr(1, 66700) and caseB/den > Fr(1, 66700), float(const)
# m = 3 when D < 1/100: 2 sqrt(11 D) + D < 1  <=  (2*0.3317+0.01)
assert (Fr(1, 100)*11) < Fr(3317, 10000)**2 and 2*Fr(3317, 10000) + Fr(1, 100) < 1
assert Fr(667, 2) == Fr(3335, 10) and 2*66700 == 133400
print("caseB", float(caseB), "lin", float(lin), "const", float(const), "OK")
