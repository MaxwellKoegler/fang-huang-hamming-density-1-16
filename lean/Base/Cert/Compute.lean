/-!
# Computable certificate checker for the middle regime (core Lean only, `Rat` arithmetic)

Everything here is plain executable code over `Rat`; soundness is proved in `Base.Cert.Sound`.
-/

namespace HCert

/-- outward rounding grid `2^-64` -/
def DEN : Rat := 18446744073709551616

def rdn (q : Rat) : Rat := ((q * DEN).floor : Rat) / DEN
def rup (q : Rat) : Rat := -rdn (-q)

/-- absolute value -/
def qa (x : Rat) : Rat := if x < 0 then -x else x

/-- closed rational interval (no invariant required) -/
structure Iv where
  lo : Rat
  hi : Rat
deriving Repr

def Iv.add (a b : Iv) : Iv := ⟨rdn (a.lo + b.lo), rup (a.hi + b.hi)⟩
def Iv.sub (a b : Iv) : Iv := ⟨rdn (a.lo - b.hi), rup (a.hi - b.lo)⟩
def Iv.mul (a b : Iv) : Iv :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨rdn (min (min p1 p2) (min p3 p4)), rup (max (max p1 p2) (max p3 p4))⟩

/-- Taylor data: `(Σ_{j<n} Re((ix)^j)/j!, Σ_{j<n} Im((ix)^j)/j!, x^n/n!)` -/
def tc : Nat → Rat → Rat × Rat × Rat
  | 0, _ => (0, 0, 1)
  | n + 1, x =>
    let r := tc n x
    let c := r.1
    let s := r.2.1
    let t := r.2.2
    let c' := if n % 4 = 0 then c + t else if n % 4 = 2 then c - t else c
    let s' := if n % 4 = 1 then s + t else if n % 4 = 3 then s - t else s
    (c', s', t * x / (n + 1))

def NT : Nat := 50

/-- enclosures of `cos x` and `sin x` at a rational point -/
def cosPt (x : Rat) : Iv × Iv :=
  let r := tc NT x
  let R := 2 * qa r.2.2
  if 2 * qa x ≤ (NT : Rat) + 1 then
    (⟨rdn (r.1 - R), rup (r.1 + R)⟩, ⟨rdn (r.2.1 - R), rup (r.2.1 + R)⟩)
  else (⟨-1, 1⟩, ⟨-1, 1⟩)

def GR : Nat := 4096
def TABN : Nat := 7 * 4096 + 1

def tab : Array (Iv × Iv) := Array.ofFn (n := TABN) fun j => cosPt ((j.val : Rat) / (GR : Rat))

def cosAt (j : Nat) : Iv × Iv :=
  if h : j < tab.size then tab[j] else cosPt ((j : Rat) / (GR : Rat))

/-- enclosure of `cos x` for all real `x ∈ [x1, x2]` -/
def cosRange (x1 x2 : Rat) : Iv :=
  let mid := (x1 + x2) / 2
  let j := (mid * (GR : Rat) + 1 / 2).floor.toNat
  let m : Rat := (j : Rat) / (GR : Rat)
  let cs := cosAt j
  let D1 := x1 - m
  let D2 := x2 - m
  let d := max (qa D1) (qa D2)
  let cD : Iv := ⟨rdn (1 - d * d / 2), 1⟩
  let sD : Iv := ⟨rdn (D1 - d * d * d / 6), rup (D2 + d * d * d / 6)⟩
  Iv.sub (Iv.mul cs.1 cD) (Iv.mul cs.2 sD)

def supAbs (c : Iv) : Rat := min 1 (max (qa c.lo) (qa c.hi))
def infAbs (c : Iv) : Rat := if 0 < c.lo then c.lo else if c.hi < 0 then -c.hi else 0

/-- `π` bounds (Mathlib `Real.pi_gt_d20`, `Real.pi_lt_d20`) -/
def PLO : Rat := 314159265358979323846 / 100000000000000000000
def PHI : Rat := 314159265358979323847 / 100000000000000000000

/-- outer rational interval for `k π α / 3`, `α ∈ [a1, a2]`, `0 ≤ a1` -/
def xlo (k : Nat) (a1 : Rat) : Rat := rdn ((k : Rat) * PLO * a1 / 3)
def xhi (k : Nat) (a2 : Rat) : Rat := rup ((k : Rat) * PHI * a2 / 3)

def SQ : Rat := 340282366920938463463374607431768211456  -- 2^128
def SQR : Rat := 18446744073709551616 -- 2^64

def sqrtLo (q : Rat) : Rat := if q ≤ 0 then 0 else ((q * SQ).floor.toNat.sqrt : Rat) / SQR
def sqrtHi (q : Rat) : Rat := if q ≤ 0 then 0 else (((q * SQ).floor + 1).toNat.sqrt + 1 : Rat) / SQR

def powUp (x : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => rup (powUp x n * x)
def powDn (x : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => rdn (powDn x n * x)

/-- `Σ_{j<n} x^j/j!` -/
def expSum : Nat → Rat → Rat × Rat
  | 0, _ => (0, 1)
  | n + 1, x => let r := expSum n x; (r.1 + r.2, r.2 * x / (n + 1))

/-- upper bound for `exp (-t)` (valid for `t ≥ 0`) -/
def expNegUp (t : Rat) : Rat :=
  let t' := rdn t
  if t' ≤ 0 then 1 else
  let y := rup (1 / (expSum 20 (t' / 64)).1)
  let sq := fun z : Rat => rup (z * z)
  sq (sq (sq (sq (sq (sq y)))))

/-- cell endpoints `e_0..e_4` -/
def ee : Nat → Rat
  | 0 => 3 / 8
  | 1 => 1 / 2
  | 2 => 3 / 4
  | 3 => 9 / 10
  | _ => 1

/-- sign of `cos (k π a / 3)` on cell `j ∈ {1,..,4}`, `k ∈ {1,..,6}` (Table 1 of the paper) -/
def sg : Nat → Nat → Int
  | 1, _ => 1
  | 2, j => if j ≤ 2 then 1 else -1
  | 3, j => if j ≤ 1 then 1 else -1
  | 4, _ => -1
  | 5, j => if j ≤ 3 then -1 else 1
  | _, j => if j ≤ 2 then -1 else 1

/-- the majorant coefficients `c_1..c_6` of `Φ₆` -/
def cc : Nat → Rat
  | 0 => -14449 / 5000
  | 1 => 34447 / 10000
  | 2 => -3671 / 5000
  | 3 => 1227 / 5000
  | 4 => -803 / 10000
  | 5 => 89 / 5000
  | _ => -11 / 10000

/-- lower bound for `|cos (k π a / 3)|` at the point `a` -/
def ptLo (k : Nat) (a : Rat) : Rat := infAbs (cosRange (xlo k a) (xhi k a))

def cellUB (k j N : Nat) (mlo mhi : Rat) : Rat :=
  let a1 := max (ee (j - 1)) (sqrtLo (mlo / N))
  let a2 := min (ee j) (sqrtHi (mhi / N))
  powUp (supAbs (cosRange (xlo k a1) (xhi k a2))) N

def cellLBAux (k N : Nat) (l r cl cr mlo mhi : Rat) : Nat → Rat → Rat
  | 0, acc => acc
  | p + 1, acc =>
    let q := N - 1 - p
    let off := (p : Rat) * l * l + (q : Rat) * r * r
    let flo := max (l * l) (mlo - off)
    let fhi := min (r * r) (mhi - off)
    if flo ≤ fhi then
      let v := rdn (rdn (powDn cl p * powDn cr q) *
        infAbs (cosRange (xlo k (sqrtLo flo)) (xhi k (sqrtHi fhi))))
      cellLBAux k N l r cl cr mlo mhi p (min acc v)
    else cellLBAux k N l r cl cr mlo mhi p acc

def cellLB (k j N : Nat) (mlo mhi : Rat) : Rat :=
  let l := ee (j - 1)
  let r := ee j
  cellLBAux k N l r (ptLo k l) (ptLo k r) mlo mhi N 1

/-- exponent coefficient `μ_k` with pool bound `exp (-μ_k π² s)` -/
def mu : Nat → Rat
  | 5 => 1 / 2
  | 6 => 2 / 9
  | k => (k : Rat) * k / 18

def poolUB (k : Nat) (slo : Rat) : Rat :=
  if slo ≤ 0 then 1 else expNegUp (mu k * PLO * PLO * slo)

def poolLBAux (k : Nat) (cr slo shi : Rat) : Nat → Rat → Rat
  | 0, acc => acc
  | q + 1, acc =>
    let off := (q : Rat) * 9 / 64
    let flo := max 0 (slo - off)
    let fhi := min (9 / 64) (shi - off)
    if flo ≤ fhi then
      let v := rdn (powDn cr q * infAbs (cosRange (xlo k (sqrtLo flo)) (xhi k (sqrtHi fhi))))
      poolLBAux k cr slo shi q (min acc v)
    else poolLBAux k cr slo shi q acc

def poolLB (k : Nat) (slo shi : Rat) : Rat :=
  poolLBAux k (ptLo k (3 / 8)) slo shi ((shi * 64 / 9).floor.toNat + 1) 1

/-- a box: counts `n₁..n₄` and mass intervals -/
structure Box where
  n1 : Nat
  n2 : Nat
  n3 : Nat
  n4 : Nat
  l1 : Rat
  h1 : Rat
  l2 : Rat
  h2 : Rat
  l3 : Rat
  h3 : Rat
  l4 : Rat
  h4 : Rat
deriving Repr

def sgnProd (k : Nat) (b : Box) : Int :=
  sg k 1 ^ b.n1 * sg k 2 ^ b.n2 * sg k 3 ^ b.n3 * sg k 4 ^ b.n4

def cellUBo (k j N : Nat) (mlo mhi : Rat) : Rat := if N = 0 then 1 else cellUB k j N mlo mhi
def cellLBo (k j N : Nat) (mlo mhi : Rat) : Rat := if N = 0 then 1 else cellLB k j N mlo mhi

def slo (b : Box) : Rat := max 0 (4 - (b.h1 + b.h2 + b.h3 + b.h4))
def shi (b : Box) : Rat := 4 - (b.l1 + b.l2 + b.l3 + b.l4)

def termK (k : Nat) (b : Box) : Rat :=
  let c := cc k
  let σ := sgnProd k b
  if (k ≤ 4 ∨ shi b ≤ 0) ∧ c * σ < 0 then
    let lb := rdn (rdn (rdn (rdn (cellLBo k 1 b.n1 b.l1 b.h1 * cellLBo k 2 b.n2 b.l2 b.h2) *
      cellLBo k 3 b.n3 b.l3 b.h3) * cellLBo k 4 b.n4 b.l4 b.h4) *
      (if k ≤ 4 then poolLB k (slo b) (shi b) else 1))
    c * σ * lb
  else
    let ub := rup (rup (rup (rup (cellUBo k 1 b.n1 b.l1 b.h1 * cellUBo k 2 b.n2 b.l2 b.h2) *
      cellUBo k 3 b.n3 b.l3 b.h3) * cellUBo k 4 b.n4 b.l4 b.h4) * poolUB k (slo b))
    qa c * ub

def boxBound (b : Box) : Rat :=
  4 + cc 0 + termK 1 b + termK 2 b + termK 3 b + termK 4 b + termK 5 b + termK 6 b

def discard (b : Box) : Bool :=
  decide (4 < b.l1 + b.l2 + b.l3 + b.l4) || decide (b.h2 + b.h3 + b.h4 < 3 / 2)

/-- split the widest coordinate -/
def split (b : Box) : Box × Box :=
  let w1 := b.h1 - b.l1
  let w2 := b.h2 - b.l2
  let w3 := b.h3 - b.l3
  let w4 := b.h4 - b.l4
  if w2 ≤ w1 ∧ w3 ≤ w1 ∧ w4 ≤ w1 then
    let m := (b.l1 + b.h1) / 2; ({b with h1 := m}, {b with l1 := m})
  else if w3 ≤ w2 ∧ w4 ≤ w2 then
    let m := (b.l2 + b.h2) / 2; ({b with h2 := m}, {b with l2 := m})
  else if w4 ≤ w3 then
    let m := (b.l3 + b.h3) / 2; ({b with h3 := m}, {b with l3 := m})
  else
    let m := (b.l4 + b.h4) / 2; ({b with h4 := m}, {b with l4 := m})

/-- branch and bound; returns `(ok, number of leaves)` -/
def bb (thr : Rat) : Nat → Box → Bool × Nat
  | 0, b => (discard b || decide (boxBound b < thr), 1)
  | fuel + 1, b =>
    if discard b then (true, 1)
    else if boxBound b < thr then (true, 1)
    else
      let s := split b
      let r1 := bb thr fuel s.1
      if r1.1 then
        let r2 := bb thr fuel s.2
        (r2.1, r1.2 + r2.2)
      else (false, r1.2)

def box0 (n1 n2 n3 n4 : Nat) : Box :=
  { n1, n2, n3, n4,
    l1 := n1 * (9 / 64), h1 := min (n1 * (1 / 4)) 4,
    l2 := n2 * (1 / 4), h2 := min (n2 * (9 / 16)) 4,
    l3 := n3 * (9 / 16), h3 := min (n3 * (81 / 100)) 4,
    l4 := n4 * (81 / 100), h4 := if n4 = 4 then 23 / 6 else min (n4 : Rat) 4 }

def DEPTH : Nat := 60

def checkN (thr : Rat) (n1 n2 n3 n4 : Nat) : Bool × Nat := bb thr DEPTH (box0 n1 n2 n3 n4)

end HCert
