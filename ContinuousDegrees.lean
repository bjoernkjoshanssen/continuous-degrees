module

public import ContinuousDegrees.Representations
public import RequestProject.TuringTwoConeMain

/-!
# Rigidity of the continuous degrees

The only external rigidity result used here is the comparison of principal
Turing cones in the pinned tt-auto project.
-/

@[expose] public section
namespace ContinuousDegrees

/-- Rigidity in the equivalent presentation by spectra of names. -/
theorem spectrum_fixed (π : ContinuousDegree ≃o ContinuousDegree) (x : ContinuousDegree) :
    π x = x :=
  fixed_of_two_cones OAI.TuringRigidity.TwoConeMain.cones_orderIso_iff π x

/-- Miller's continuous degrees are rigid. -/
theorem rigidity (π : Dr ≃o Dr) : π = OrderIso.refl Dr :=
  rigidity_of_two_cones OAI.TuringRigidity.TwoConeMain.cones_orderIso_iff π

/-- Every order automorphism fixes every degree. -/
theorem fixed (π : Dr ≃o Dr) (x : Dr) : π x = x := by
  rw [rigidity π]
  rfl

end ContinuousDegrees
