module

public import ContinuousDegrees.Enumeration
public import ContinuousDegrees.Cones

/-!
# Miller's uniform representation reducibility

Each name supplies a rational approximation for each coordinate at each
precision. The quotient is defined using a single program on all names.
The spectrum characterization, including its uniformity direction, is
proved below.
-/

@[expose] public section
namespace ContinuousDegrees
open OAI.TuringRigidity ContinuousDegrees.Cube

/-- One oracle program takes **every** name of y to a name of x. -/
def RepReduces (x y : Point) : Prop :=
  ∃ e : OracleCode, ∀ p : Baire, IsName y p →
    ∃ q : Baire, OracleCode.eval (lift p) e = lift q ∧ IsName x q

/-- The spectrum criterion for representation reducibility on the Hilbert cube. -/
theorem repReduces_iff (x y : Point) :
    RepReduces x y ↔ names y ⊆ names x := by
  classical
  constructor
  · rintro ⟨e, he⟩ t ⟨W, hw, hy⟩
    obtain ⟨P, hP, hp⟩ := name_from_cuts (W := fun _ : Unit => W) (fun _ => hy)
    choose Q hQ hq using fun i => he (P i) (hp i)
    have hPQ : Uniform P Q := ⟨e, hQ⟩
    obtain ⟨V, hV, hv⟩ := cuts_from_name hq
    obtain ⟨d, hd⟩ := (hP.trans hPQ).trans hV
    have hle : degree (V ()) ≤ degree W :=
      (OracleCode.turingReducible_iff_exists_code _ _).mpr ⟨d, hd ()⟩
    exact ⟨V (), hle.trans hw, hv ()⟩
  · intro h
    let I := {p : Baire // IsName y p}
    obtain ⟨W, hW, hw⟩ := cuts_from_name (P := fun i : I => i.val) (fun i => i.property)
    obtain ⟨V, hV, hv⟩ := Selman.uniformize h hw
    obtain ⟨Q, hQ, hq⟩ := name_from_cuts hv
    obtain ⟨e, he⟩ := (hW.trans hV).trans hQ
    exact ⟨e, fun p hp => ⟨Q ⟨p, hp⟩, he ⟨p, hp⟩, hq ⟨p, hp⟩⟩⟩

instance : IsPreorder Point RepReduces where
  refl x := (repReduces_iff x x).mpr Set.Subset.rfl
  trans x y z h k := (repReduces_iff x z).mpr
    (((repReduces_iff y z).mp k).trans ((repReduces_iff x y).mp h))

/-- Miller's continuous degrees, presented as sequences in the unit interval
modulo mutual uniform representation reducibility. -/
def Dr := Antisymmetrization Point RepReduces

instance : PartialOrder Dr :=
  @instPartialOrderAntisymmetrization Point
    { le := RepReduces
      lt x y := RepReduces x y ∧ ¬ RepReduces y x
      lt_iff_le_not_ge _ _ := Iff.rfl
      le_refl x := (repReduces_iff x x).mpr Set.Subset.rfl
      le_trans x y z h k := (repReduces_iff x z).mpr
        (((repReduces_iff y z).mp k).trans ((repReduces_iff x y).mp h)) }

namespace Dr

def mk (x : Point) : Dr := toAntisymmetrization RepReduces x

@[simp] theorem mk_le_mk (x y : Point) : mk x ≤ mk y ↔ RepReduces x y := Iff.rfl

theorem mk_eq_mk (x y : Point) : mk x = mk y ↔ RepReduces x y ∧ RepReduces y x :=
  Quotient.eq

theorem mk_surjective : Function.Surjective mk :=
  fun d => ⟨ofAntisymmetrization RepReduces d, toAntisymmetrization_ofAntisymmetrization _ d⟩

open ContinuousDegree

def toSpectrum : Dr → ContinuousDegree :=
  Quotient.lift ofPoint (by
    intro x y h
    exact le_antisymm ((repReduces_iff x y).mp h.1) ((repReduces_iff y x).mp h.2))

@[simp] theorem toSpectrum_mk (x : Point) : toSpectrum (mk x) = ofPoint x := rfl

theorem toSpectrum_le (a b : Dr) : toSpectrum a ≤ toSpectrum b ↔ a ≤ b := by
  obtain ⟨x, rfl⟩ := mk_surjective a
  obtain ⟨y, rfl⟩ := mk_surjective b
  exact (repReduces_iff x y).symm

/-- Passage between uniform degrees and the order used for the proof. -/
noncomputable def spectrumIso : Dr ≃o ContinuousDegree := by
  apply OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff toSpectrum toSpectrum_le)
  intro d
  obtain ⟨x, rfl⟩ := ofPoint_surjective d
  exact ⟨mk x, rfl⟩

end Dr

theorem rigidity_of_two_cones
    (twoCones : ∀ a b : Degree, Nonempty (Set.Ici a ≃o Set.Ici b) ↔ a = b)
    (π : Dr ≃o Dr) : π = OrderIso.refl Dr := by
  let e := Dr.spectrumIso
  let σ := (e.symm.trans π).trans e
  apply DFunLike.ext
  intro x
  apply e.injective
  simpa [σ] using fixed_of_two_cones twoCones σ (e x)

end ContinuousDegrees
