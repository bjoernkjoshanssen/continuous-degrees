module

public import ContinuousDegrees.Separation

/-!
# From pairwise rigidity of Turing cones to rigidity of continuous degrees

An automorphism acts on the suborder defined by the diamond predicate D.
Above a good base, this suborder is precisely an ordinary Turing cone.
The inverse-image argument avoids assuming any preservation of totality.
-/

@[expose] public section
namespace ContinuousDegrees
open OAI.TuringRigidity ContinuousDegree

/-- The part of D lying above x. -/
abbrev Region (x : ContinuousDegree) :=
  {y : ContinuousDegree // x ≤ y ∧ DiamondCupped y}

theorem good_of_above {s : Degree} (hs : Good s) {x : ContinuousDegree}
    (h : total s ≤ x) (hd : DiamondCupped x) : ∃ t, Good t ∧ total t = x := by
  obtain ⟨t, rfl⟩ := hd.total_above h hs.positive
  exact ⟨t, hs.mono (total_le_total.mp h), rfl⟩

noncomputable def coneIso {s : Degree} (hs : Good s) :
    Set.Ici s ≃o Region (total s) := by
  let f : Set.Ici s → Region (total s) := fun t =>
    ⟨total t.val, total_le_total.mpr t.property, (hs.mono t.property).cupped⟩
  apply OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff f (fun _ _ => total_le_total))
  rintro ⟨x, hx, hd⟩
  obtain ⟨t, _, rfl⟩ := good_of_above hs hx hd
  exact ⟨⟨t, total_le_total.mp hx⟩, rfl⟩

noncomputable def regionIso (π : ContinuousDegree ≃o ContinuousDegree)
    (x : ContinuousDegree) : Region x ≃o Region (π x) := by
  let f : Region x → Region (π x) := fun y =>
    ⟨π y.val, π.monotone y.property.1, y.property.2.map π⟩
  apply OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff f (fun _ _ => π.le_iff_le))
  rintro ⟨z, hz, hd⟩
  obtain ⟨y, rfl⟩ := π.surjective z
  have hy : DiamondCupped y := by simpa using hd.map π.symm
  exact ⟨⟨y, π.le_iff_le.mp hz, hy⟩, rfl⟩

section
variable (twoCones : ∀ a b : Degree, Nonempty (Set.Ici a ≃o Set.Ici b) ↔ a = b)
include twoCones

theorem bases_eq (π : ContinuousDegree ≃o ContinuousDegree)
    {s t : Degree} (hs : Good s) (ht : Good t) (he : π (total s) = total t) :
    s = t := by
  have e := regionIso π (total s)
  rw [he] at e
  exact (twoCones s t).mp ⟨((coneIso hs).trans e).trans (coneIso ht).symm⟩

/-- Pull a good upper bound back along the automorphism. This preimage
lies in D above a good total base, so the two-cone comparison applies. -/
theorem fixed_good (π : ContinuousDegree ≃o ContinuousDegree)
    {s : Degree} (hs : Good s) : π (total s) = total s := by
  have hle : total s ≤ π (total s) := by
    apply le_of_good_bounds
    intro t ht h
    have hp : total s ≤ π.symm (total t) := by simpa using π.symm.monotone h
    obtain ⟨r, hr, he⟩ := good_of_above hs hp (ht.cupped.map π.symm)
    have hrt : π (total r) = total t := by rw [he, π.apply_symm_apply]
    rw [← he, bases_eq twoCones π hr ht hrt] at hp
    exact hp
  obtain ⟨t, ht, he⟩ := good_of_above hs hle (hs.cupped.map π)
  exact he.symm.trans (congrArg total (bases_eq twoCones π hs ht he.symm).symm)

theorem fixed_of_two_cones (π : ContinuousDegree ≃o ContinuousDegree) (x : ContinuousDegree) :
    π x = x := by
  apply le_antisymm
  · apply le_of_good_bounds
    intro t ht hx
    exact (π.monotone hx).trans_eq (fixed_good twoCones π ht)
  · apply le_of_good_bounds
    intro t ht hx
    exact π.le_iff_le.mp (hx.trans_eq (fixed_good twoCones π ht).symm)

end
end ContinuousDegrees
