module

import ContinuousSolution
import Lean.Util.CollectAxioms

/- Run with `lake env lean scripts/Check.lean`. -/

open ContinuousDegrees ContinuousDegrees.Cube OAI.TuringRigidity

-- Spell out the quantifier order and the meaning of the quotient.
example (x y : ℕ → Set.Icc (0 : ℝ) 1) :
    Dr.mk x ≤ Dr.mk y ↔
      ∃ e : OracleCode, ∀ p : ℕ → ℕ,
        (∀ n k : ℕ, |(y n).val - (p (Nat.pair n k) : ℝ) / 4^k| < 1 / 4^k) →
        ∃ q : ℕ → ℕ, OracleCode.eval (lift p) e = lift q ∧
          ∀ n k : ℕ, |(x n).val - (q (Nat.pair n k) : ℝ) / 4^k| < 1 / 4^k := by
  simp only [Dr.mk_le_mk, RepReduces, isName_iff]

example (x y : Point) : Dr.mk x = Dr.mk y ↔ RepReduces x y ∧ RepReduces y x :=
  Dr.mk_eq_mk x y

example : Function.Surjective Dr.mk := Dr.mk_surjective

example (π : Dr ≃o Dr) : π = OrderIso.refl Dr := rigidity π
example (π : Dr ≃o Dr) : ∀ x, π x = x := fixed π

#print axioms ContinuousDegrees.repReduces_iff
#print axioms ContinuousDegrees.Cube.almost_total
#print axioms ContinuousDegrees.separate
#print axioms ContinuousDegrees.rigidity_of_two_cones
#print axioms OAI.TuringRigidity.TwoConeMain.cones_orderIso_iff
#print axioms ContinuousDegrees.rigidity
#print axioms ContinuousDegrees.fixed
#print axioms ContinuousDegrees.Palomar.exists_presentation
#print axioms ContinuousDegrees.Palomar.rigidity

-- Reject extra assumptions even when the printed output goes unread.
run_cmd do
  for decl in [``repReduces_iff, ``almost_total, ``separate, ``rigidity_of_two_cones,
      ``OAI.TuringRigidity.TwoConeMain.cones_orderIso_iff, ``rigidity, ``fixed,
      ``Palomar.exists_presentation, ``Palomar.rigidity] do
    for a in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "{decl} depends on unexpected axiom {a}"
