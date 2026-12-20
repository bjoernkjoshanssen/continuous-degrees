module

public import ContinuousDegrees.Mask

/-!
# Separating continuous degrees by good total degrees

First add G, then a tree code R, then a third real. Each step preserves the
failure to enumerate a given set. The extra requirements at the second step
make G and R a minimal pair even for enumeration spectra, and give their
join the cupping property. The third step gives a strict upper bound.
-/

@[expose] public section
namespace ContinuousDegrees
open OAI.TuringRigidity ContinuousDegree

namespace Forcing

/-- Every set c.e. in both oracles is already c.e. -/
def Minimal (G R : Oracle) : Prop :=
  ∀ B : Set ℕ, degree G ∈ spectrum B → degree R ∈ spectrum B → ⊥ ∈ spectrum B

theorem minimal (G : Oracle) : Typical (Minimal G) := by
  let S := {B : Set ℕ | degree G ∈ spectrum B ∧ ⊥ ∉ spectrum B}
  have hc : S.Countable := (countable_enumerated (degree G)).mono (fun _ h => h.1)
  have : Countable S := hc.to_subtype
  refine ⟨S × OracleCode, inferInstance, fun i => Avoid i.1.val zero i.2, ?_, ?_⟩
  · intro i
    exact avoid_dense i.1.property.2 i.2
  · intro R h B hg hr
    by_contra hb
    have hm : degree (join zero R) ∉ spectrum B :=
      avoid_of_all (fun e => h (⟨B, hg, hb⟩, e))
    exact hm (spectrum_up hr (show degree R ≤ degree (join zero R) from reduces_join_right _ _))

theorem diamond_of_tree {G R : Oracle} (hr : ¬ degree R ≤ degree G)
    (hp : ¬ degree G ≤ ⊥) (hm : Minimal G R) :
    Diamond (total (degree G ⊔ degree R)) := by
  have hg : ¬ degree G ≤ degree R := by
    intro h
    have hc := hm (Cube.cuts (Cube.vertex G))
    change degree G ∈ Cube.names (Cube.vertex G) → degree R ∈ Cube.names (Cube.vertex G) →
      ⊥ ∈ Cube.names (Cube.vertex G) at hc
    rw [Cube.vertex_names] at hc
    exact hp (hc (le_refl (degree G)) h)
  refine ⟨total (degree G), total (degree R), total_lt_total.mpr ?_,
    total_lt_total.mpr ?_, joins_total _ _, ?_⟩
  · exact lt_of_le_not_ge le_sup_left (fun h => hr (le_sup_right.trans h))
  · exact lt_of_le_not_ge le_sup_right (fun h => hg (le_sup_left.trans h))
  · intro x h1 h2
    apply le_total.mpr
    obtain ⟨B, hb⟩ := x.realized
    rw [hb]
    exact hm B (hb ▸ le_total.mp h1) (hb ▸ le_total.mp h2)

theorem good_extension {Z : Oracle} {A : Set ℕ} (ha : degree Z ∉ spectrum A) :
    ∃ t, Good t ∧ degree Z ≤ t ∧ t ∉ spectrum A := by
  obtain ⟨G, hG, h1⟩ := fresh ha
  have hG0 : ¬ degree G ≤ ⊥ := fun h => hG (h.trans bot_le)
  obtain ⟨R, hR, hm, hs, hp, h2⟩ :=
    ((diagonal G).and ((minimal G).and (slots.and ((avoidsCone hG0).and
      (avoid h1))))).exists_oracle
  obtain ⟨T, hT, h3⟩ := fresh h2
  let u := degree Z ⊔ degree G ⊔ degree R
  have hu : degree G ⊔ degree R ≤ u := sup_le_sup_right le_sup_right _
  have ht : u < u ⊔ degree T :=
    lt_of_le_not_ge le_sup_left (fun h => hT (le_sup_right.trans h))
  exact ⟨u ⊔ degree T, ⟨degree G ⊔ degree R, hu.trans_lt ht, diamond_of_tree hR hG0 hm,
    cups_of_tree hs hp⟩, (le_sup_left.trans le_sup_left).trans ht.le, h3⟩

end Forcing

/-- Good total degrees separate every failure of the order relation. -/
theorem separate {x y : ContinuousDegree} (hne : ¬ x ≤ y) :
    ∃ t : Degree, Good t ∧ y ≤ total t ∧ ¬ x ≤ total t := by
  obtain ⟨s, hy, hx⟩ := Set.not_subset.mp (show ¬ y.upper ⊆ x.upper from hne)
  obtain ⟨Z, rfl⟩ := degree_surjective s
  obtain ⟨A, he⟩ := x.realized
  rw [he] at hx
  obtain ⟨t, ht, hz, hne⟩ := Forcing.good_extension hx
  refine ⟨t, ht, le_total.mpr (upper_mono hy hz), ?_⟩
  rw [le_total, he]
  exact hne

theorem le_of_good_bounds {x y : ContinuousDegree}
    (h : ∀ t : Degree, Good t → y ≤ total t → x ≤ total t) : x ≤ y := by
  by_contra hn
  obtain ⟨t, ht, hy, hx⟩ := separate hn
  exact hx (h t ht hy)

end ContinuousDegrees
