module

public import ContinuousDegrees.Spectrum

/-!
# Detecting total degrees on upper cones

It suffices to recognize total degrees *above a positive total base*. In this
region the elementary argument with almost totality does not need Miller's
no-quasiminimality theorem.
-/

@[expose] public section
namespace ContinuousDegrees
open OAI.TuringRigidity

namespace ContinuousDegree

variable {a b x : ContinuousDegree} {t : Degree}

/-- Order-theoretic least upper bound. This avoids requiring any ambient
lattice structure on continuous degrees. -/
def Joins (a b x : ContinuousDegree) : Prop :=
  ∀ y, x ≤ y ↔ a ≤ y ∧ b ≤ y

theorem Joins.left (h : Joins a b x) : a ≤ x := ((h x).mp le_rfl).1
theorem Joins.right (h : Joins a b x) : b ≤ x := ((h x).mp le_rfl).2

theorem Joins.map (h : Joins a b x) (π : ContinuousDegree ≃o ContinuousDegree) :
    Joins (π a) (π b) (π x) := by
  intro y
  obtain ⟨z, rfl⟩ := π.surjective y
  simp only [π.le_iff_le, h z]

theorem Joins.upper_eq (h : Joins a b x) : x.upper = a.upper ∩ b.upper := by
  ext s
  exact le_total.symm.trans ((h (total s)).trans (and_congr le_total le_total))

theorem joins_total (s t : Degree) : Joins (total s) (total t) (total (s ⊔ t)) := by
  intro y
  change (y.upper ⊆ Set.Ici (s ⊔ t)) ↔ (y.upper ⊆ Set.Ici s) ∧ (y.upper ⊆ Set.Ici t)
  simp only [← Set.Ici_inter_Ici, Set.subset_inter_iff]

theorem isTotal_of_new (h : Joins a b x) (ha : IsTotal a) (hab : ¬ a ≤ b) :
    IsTotal x := by
  obtain ⟨s, rfl⟩ := ha
  obtain ⟨u, hu⟩ := b.almostTotal s hab
  exact ⟨u, ContinuousDegree.ext (hu.symm.trans ((Set.inter_comm _ _).trans h.upper_eq.symm))⟩

/-- A nontotal proper join cannot acquire a total lower bound missing
from either summand. Intersecting with the cone above that bound first
would make the intermediate join total. -/
theorem Joins.inherit_left (h : Joins a b x) (hb : b < x) (hx : ¬ IsTotal x)
    (ht : total t ≤ x) : total t ≤ a := by
  by_contra hn
  obtain ⟨s, hs⟩ := a.almostTotal t hn
  have ha : a ≤ total s := by
    change Set.Ici s ⊆ a.upper
    rw [← hs]
    exact Set.inter_subset_left
  have hxs : total s ≤ x := by
    change x.upper ⊆ Set.Ici s
    rw [← hs]
    exact Set.subset_inter h.left ht
  have h' : Joins (total s) b x := by
    intro y
    exact ⟨fun hy => ⟨hxs.trans hy, h.right.trans hy⟩,
      fun hy => (h y).mpr ⟨ha.trans hy.1, hy.2⟩⟩
  exact hx (isTotal_of_new h' ⟨s, rfl⟩ (fun hsb => hb.not_ge ((h' b).mpr ⟨hsb, le_rfl⟩)))

/-- Top of a diamond with bottom zero. -/
def Diamond (x : ContinuousDegree) : Prop :=
  ∃ a b, a < x ∧ b < x ∧ Joins a b x ∧ ∀ y, y ≤ a → y ≤ b → y ≤ ⊥

/-- The predicate D from the note. -/
def DiamondCupped (x : ContinuousDegree) : Prop :=
  ∃ a b, a < x ∧ b < x ∧ Diamond a ∧ Joins a b x

theorem Diamond.map (h : Diamond x) (π : ContinuousDegree ≃o ContinuousDegree) :
    Diamond (π x) := by
  obtain ⟨a, b, ha, hb, hj, hm⟩ := h
  refine ⟨π a, π b, π.lt_iff_lt.mpr ha, π.lt_iff_lt.mpr hb, hj.map π, ?_⟩
  intro y hy hz
  obtain ⟨w, rfl⟩ := π.surjective y
  simpa only [π.map_bot] using π.monotone (hm w (π.le_iff_le.mp hy) (π.le_iff_le.mp hz))

theorem DiamondCupped.map (h : DiamondCupped x) (π : ContinuousDegree ≃o ContinuousDegree) :
    DiamondCupped (π x) := by
  obtain ⟨a, b, ha, hb, hd, hj⟩ := h
  exact ⟨π a, π b, π.lt_iff_lt.mpr ha, π.lt_iff_lt.mpr hb, hd.map π, hj.map π⟩

theorem Diamond.total_above (h : Diamond x) (ht : total t ≤ x) (hp : ¬ t ≤ ⊥) :
    IsTotal x := by
  obtain ⟨a, b, ha, hb, hj, hm⟩ := h
  by_contra hn
  have h' : Joins b a x := fun y => (hj y).trans and_comm
  exact hp (total_le_total.mp (hm _ (hj.inherit_left hb hn ht) (h'.inherit_left ha hn ht)))

theorem DiamondCupped.total_above (h : DiamondCupped x) (ht : total t ≤ x) (hp : ¬ t ≤ ⊥) :
    IsTotal x := by
  obtain ⟨a, b, _, hb, hd, hj⟩ := h
  by_contra hn
  have ha := hd.total_above (hj.inherit_left hb hn ht) hp
  exact hn (isTotal_of_new hj ha (fun hab => hb.not_ge ((hj b).mpr ⟨hab, le_rfl⟩)))

end ContinuousDegree

open ContinuousDegree

/-- Cupping in the ordinary Turing degrees. -/
def Cups (a : Degree) : Prop := ∀ t : Degree, a < t → ∃ b : Degree, b < t ∧ a ⊔ b = t

/-- Turing degrees strictly bounding a diamond top with the cupping property. -/
def Good (t : Degree) : Prop :=
  ∃ a : Degree, a < t ∧ Diamond (total a) ∧ Cups a

theorem Good.mono {s t : Degree} (h : Good s) (le : s ≤ t) : Good t := by
  obtain ⟨a, ha, hd, hc⟩ := h
  exact ⟨a, ha.trans_le le, hd, hc⟩

theorem Good.positive {s : Degree} (h : Good s) : ¬ s ≤ ⊥ := by
  obtain ⟨a, ha, _⟩ := h
  exact fun le => ha.not_ge (le.trans bot_le)

theorem Good.cupped {s : Degree} (h : Good s) : DiamondCupped (total s) := by
  obtain ⟨a, ha, hd, hc⟩ := h
  obtain ⟨b, hb, he⟩ := hc s ha
  exact ⟨total a, total b, total_lt_total.mpr ha, total_lt_total.mpr hb, hd,
    he ▸ joins_total a b⟩

end ContinuousDegrees
