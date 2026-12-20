module

public import ContinuousDegrees.Cuts

/-!
# Shrinking base-four intervals

Inside each unit interval choose a threshold whose successive base-four
digits are 1 or 2, as prescribed by X. Strict comparison against this
threshold is witnessed at a finite stage, unless the point is trapped
in all the intervals. In the latter case the coordinate computes X.
-/

@[expose] public section
namespace ContinuousDegrees.Cube
open OAI.TuringRigidity

def Above (X : Oracle) (a : ℕ) (y : ℝ) : Prop :=
  ∃ j : ℕ, (index X a j : ℝ) + 1 < y * 4 ^ j

def Below (X : Oracle) (a : ℕ) (y : ℝ) : Prop :=
  ∃ j : ℕ, y * 4 ^ j < (index X a j : ℝ)

def Trapped (X : Oracle) (a : ℕ) (y : ℝ) : Prop :=
  ∀ j : ℕ, (index X a j : ℝ) ≤ y * 4 ^ j ∧ y * 4 ^ j ≤ (index X a j : ℝ) + 1

variable {X : Oracle} {a : ℕ} {y : ℝ}

theorem index_bounds (X : Oracle) (a j : ℕ) :
    (index X a j : ℝ) * 4 + 1 ≤ (index X a (j+1) : ℝ) ∧
    (index X a (j+1) : ℝ) + 1 ≤ (index X a j : ℝ) * 4 + 3 := by
  cases h : X j <;> norm_num [index, val, h] <;> linarith

theorem disjoint (ha : Above X a y) (hb : Below X a y) : False := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  have hu (k : ℕ) (h : i ≤ k) : (index X a k : ℝ) + 1 < y * 4 ^ k := by
    induction k, h using Nat.le_induction with
    | base => exact hi
    | succ k _ ih =>
      rw [pow_succ, ← mul_assoc]
      linarith [(index_bounds X a k).2]
  have hl (k : ℕ) (h : j ≤ k) : y * 4 ^ k < (index X a k : ℝ) := by
    induction k, h using Nat.le_induction with
    | base => exact hj
    | succ k _ ih =>
      rw [pow_succ, ← mul_assoc]
      linarith [(index_bounds X a k).1]
  linarith [hu (max i j) (le_max_left _ _), hl (max i j) (le_max_right _ _)]

theorem strict_cell (h : Trapped X a y) (j : ℕ) :
    (index X a j : ℝ) < y * 4 ^ j ∧ y * 4 ^ j < (index X a j : ℝ) + 1 := by
  obtain ⟨h1, h2⟩ := h (j+1)
  rw [pow_succ, ← mul_assoc] at h1 h2
  obtain ⟨h3, h4⟩ := index_bounds X a j
  constructor <;> linarith

theorem below_of_le (h : y ≤ a) : Below X a y := by
  refine ⟨1, ?_⟩
  have hi := (index_bounds X a 0).1
  simp only [index] at hi ⊢
  rw [pow_one]
  linarith

theorem above_of_le (h : (a : ℝ) + 1 ≤ y) : Above X a y := by
  refine ⟨1, ?_⟩
  have hi := (index_bounds X a 0).2
  simp only [index] at hi ⊢
  rw [pow_one]
  linarith

theorem unique_cell {z : ℝ} {i j : ℕ}
    (hi : (i : ℝ) < z ∧ z < (i : ℝ) + 1)
    (hj : (j : ℝ) < z ∧ z < (j : ℝ) + 1) : i = j := by
  have h1 : (i : ℝ) < (↑(j+1 : ℕ) : ℝ) := by push_cast; linarith
  have h2 : (j : ℝ) < (↑(i+1 : ℕ) : ℝ) := by push_cast; linarith
  norm_cast at h1 h2
  omega

/-- A trapped coordinate reveals each bit by a search for the unique
open cell of a given width that contains it. -/
theorem trapped_reads {x : Point} {n k : ℕ} (h : Trapped X a (scale x n k)) :
    names x ⊆ Set.Ici (degree X) := by
  intro t ht
  obtain ⟨Z, rfl⟩ := degree_surjective t
  obtain ⟨W, hw, he⟩ := ht
  let u := Calc.input Z
  have level := (Calc.num Z k).add (u.left.add (.num Z 1))
  have lo := (Calc.num Z 1).ask (.num Z n) level u.right.left u.right.right.left hw
  have hi := (Calc.num Z 0).ask (.num Z n) level (u.right.left.add (.num Z 1))
    u.right.right.right hw
  have mark := lo.sel hi (.num Z 0)
  have data := (u.right.left.mod (.num Z 4)).sub (.num Z 1)
  have cell (j : ℕ) :
      (index X a (j+1) : ℝ) < scale x n (k + (j+1)) ∧
      scale x n (k + (j+1)) < (index X a (j+1) : ℝ) + 1 := by
    rw [scale_add]
    exact strict_cell h _
  apply read_rows (Z := Z) (X := X)
    (mark := fun i =>
      if ask W 1 n (k + (l i + 1)) (l (r i)) (l (r (r i))) = 1
      then ask W 0 n (k + (l i + 1)) (l (r i) + 1) (r (r (r i))) else 0)
    (data := fun i => l (r i) % 4 - 1) mark data
  · intro j
    let m := index X a (j+1)
    obtain ⟨w, h1⟩ := (answered he 1 n (k + (j+1)) m).mpr (by simpa using (cell j).1)
    obtain ⟨v, h2⟩ := (answered he 0 n (k + (j+1)) (m+1)).mpr
      (by simpa [m] using (cell j).2)
    exact ⟨Nat.pair m (Nat.pair w v), by simp [h1, h2]⟩
  · intro j b hb
    simp only [l_pair, r_pair] at hb ⊢
    split at hb
    next h1 =>
      have hlo := (answered he 1 n (k + (j+1)) (l b)).mp ⟨_, h1⟩
      have hhi := (answered he 0 n (k + (j+1)) (l b+1)).mp ⟨_, hb⟩
      have hm : l b = index X a (j+1) :=
        unique_cell ⟨by simpa using hlo, by simpa using hhi⟩ (cell j)
      rw [hm, index]
      cases hX : X j <;> simp [val, hX]
    next => contradiction

end ContinuousDegrees.Cube
