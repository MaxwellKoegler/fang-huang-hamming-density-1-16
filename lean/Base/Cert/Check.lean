import Base.Cert.Box

/-!
# Running the certificate

DISCLOSED: one of the two uses of `native_decide` in the development (the other is
`HCert.phiCheck_ok` in `Base/Main.lean`).  It evaluates the
executable checker `HCert.checkAll` (all 29·17·8·5 count vectors, branch and bound at
threshold `3/2`) which, in this toolchain, adds an auxiliary axiom
`checkAll_ok._native.native_decide.ax_1_1` asserting the evaluated result (trust in the Lean
compiler/evaluator).
-/

namespace HCert

theorem checkAll_ok : checkAll = true := by native_decide

end HCert
