module

public import ContinuousDegrees.Forcing
public import ContinuousDegrees.Uniform

/-!
# Uniformizing the order on enumeration spectra

Following Selman's argument, force with finite parts of a relation
whose projection is B. Unless a fixed program above a fixed stem has
precisely the desired possible outputs A, we obtain a relation with
projection B that cannot enumerate A.
-/

@[expose] public section
namespace ContinuousDegrees.Selman
open OAI.TuringRigidity
open CommonIdeal Forcing ContinuousDegrees.Cube

def empty : Oracle := fun _ => false

/-- Only positive answers need justification. -/
def Valid (B : Set ℕ) (t : List Bool) : Prop :=
  ∀ i < t.length, t.getD i false = true → l i ∈ B

/-- Possible positive outputs on the valid extensions of s. -/
def outputs (B : Set ℕ) (e : OracleCode) (s : List Bool) : Set ℕ :=
  {n | ∃ k t, s <+: t ∧ Valid B t ∧ 1 ∈ run empty e t (Nat.pair n k)}

open Classical in
noncomputable def trim (B : Set ℕ) (G : Oracle) : Oracle :=
  fun i => if l i ∈ B then G i else false

theorem valid_prefix (B : Set ℕ) (G : Oracle) (m : ℕ) :
    Valid B (initialWord (trim B G) m) := by
  intro i hi hp
  rw [prefix_getD _ _ _ (by simpa using hi)] at hp
  by_contra hn
  simp [trim, hn] at hp

theorem projected (B : Set ℕ) : Typical (fun G => projection (trim B G) = B) := by
  let F (b : B) (G : Oracle) := ∃ k, G (Nat.pair b.val k) = true
  refine ⟨B, inferInstance, F, ?_, ?_⟩
  · intro b s
    let m := Nat.pair b.val s.length
    have hm : s.length ≤ m := Nat.right_le_pair _ _
    let H : Oracle := fun i => if i < s.length then pad s i else true
    have hh : Extends H s := by
      intro i hi
      simp [H, hi, pad]
    refine ⟨initialWord H (m+1), prefix_of_extends hh (by omega), ?_⟩
    intro G hg
    refine ⟨s.length, ?_⟩
    change G m = true
    rw [hg m (by simp), prefix_getD _ _ _ (by omega)]
    simp [H, Nat.not_lt.mpr hm]
  · intro G hg
    ext b
    constructor
    · rintro ⟨k, hk⟩
      by_contra hn
      simp [trim, hn] at hk
    · intro hb
      obtain ⟨k, hk⟩ := hg ⟨b, hb⟩
      exact ⟨k, by simpa [trim, hb] using hk⟩

theorem realize {B : Set ℕ} {s t : List Bool}
    (hs : initialWord (trim B (pad s)) s.length <+: t) (ht : Valid B t) :
    ∃ u, s <+: u ∧ ∀ G, Extends G u → Extends (trim B G) t := by
  let H : Oracle := fun i => if i < s.length then pad s i else pad t i
  have hh : Extends H s := by
    intro i hi
    simp [H, hi, pad]
  have hlen : s.length ≤ t.length := by simpa using hs.length_le
  refine ⟨initialWord H t.length, prefix_of_extends hh hlen, ?_⟩
  intro G hg i hi
  have he := hg i (by simpa using hi)
  rw [prefix_getD _ _ _ hi] at he
  by_cases h : i < s.length
  · have hu := extends_of_prefix hs (pad_extends t) i (by simpa using h)
    rw [prefix_getD _ _ _ h] at hu
    change trim B G i = pad t i
    rw [hu]
    simp [trim, he, H, h]
  · by_cases hb : l i ∈ B
    · simp [trim, he, H, h, hb, pad]
    · have hf : t.getD i false = false := by
        cases ha : t.getD i false
        · rfl
        · exact False.elim (hb (ht i hi ha))
      rw [hf]
      simp [trim, hb]

theorem avoid_dense {A B : Set ℕ} (e : OracleCode) (hne : ∀ s, outputs B e s ≠ A) :
    DenseReq (fun G => Avoid A empty e (trim B G)) := by
  intro s
  let u := initialWord (trim B (pad s)) s.length
  by_cases h : outputs B e u ⊆ A
  · obtain ⟨t, ht, hr⟩ := realize (s := s) (B := B) (t := u)
      List.prefix_rfl (valid_prefix _ _ _)
    refine ⟨t, ht, ?_⟩
    intro G hg W hw ha
    apply hne u
    apply Set.Subset.antisymm h
    rw [← ha]
    rintro n ⟨k, hk⟩
    have hh : 1 ∈ OracleCode.eval (oracleFunction (join empty (trim B G))) e (Nat.pair n k) := by
      rw [hw]
      simp [oracleFunction, hk]
    obtain ⟨m, hm⟩ := (run_approximates _ _ _ _).2 1 hh
    exact ⟨k, initialWord (trim B G) (max m u.length),
      prefix_of_extends (hr G hg) (le_max_right _ _), valid_prefix _ _ _, hm _ (le_max_left _ _)⟩
  · obtain ⟨n, ⟨k, t, hut, hv, ho⟩, hn⟩ := Set.not_subset.mp h
    obtain ⟨v, hsv, hr⟩ := realize hut hv
    refine ⟨v, hsv, ?_⟩
    intro G hg W hw ha
    have hm := run_total (hr G hg) _ _ ho
    rw [hw] at hm
    apply hn
    rw [← ha]
    exact ⟨k, by simpa [oracleFunction] using hm⟩

theorem fixed_program {A B : Set ℕ} (h : spectrum B ⊆ spectrum A) :
    ∃ e s, outputs B e s = A := by
  by_contra! hn
  have hp : Typical (fun G => degree (join empty (trim B G)) ∉ spectrum A) :=
    ⟨OracleCode, inferInstance, fun e G => Avoid A empty e (trim B G),
      fun e => avoid_dense e (hn e), fun _ => avoid_of_all⟩
  obtain ⟨G, he, hg⟩ := ((projected B).and hp).exists_oracle
  exact hg (h ⟨trim B G, reduces_join_right _ _, he⟩)

end ContinuousDegrees.Selman
