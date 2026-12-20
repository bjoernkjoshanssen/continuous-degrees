module

public import ContinuousDegrees.Calculations
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Points of the Hilbert cube

A name enumerates both strict cuts of every coordinate at the rationals
a / 4^k. These include every nonnegative dyadic rational. The comparison is
written after scaling by 4^k, so the natural-number codes need no division.
-/

@[expose] public section
namespace ContinuousDegrees.Cube
open OAI.TuringRigidity

abbrev Point := ℕ → Set.Icc (0 : ℝ) 1

def box (n k a : ℕ) := Nat.pair n (Nat.pair k a)

def scale (x : Point) (n k : ℕ) : ℝ := (x n).val * 4 ^ k

theorem scale_nonneg (x : Point) (n k : ℕ) : 0 ≤ scale x n k :=
  mul_nonneg (x n).property.1 (by positivity)

theorem scale_add (x : Point) (n k j : ℕ) :
    scale x n (k+j) = scale x n k * 4 ^ j := by
  simp only [scale, pow_add, mul_assoc]

/-- Side 1 denotes a strict lower bound. All other side codes denote
a strict upper bound. Neither side is reported in case of equality. -/
def cuts (x : Point) : Set ℕ :=
  {i | let b := r i
       if l i = 1 then (r (r b) : ℝ) < scale x (l b) (l (r b))
       else scale x (l b) (l (r b)) < (r (r b) : ℝ)}

@[simp] theorem mem_cuts (x : Point) (s n k a : ℕ) :
    Nat.pair s (box n k a) ∈ cuts x ↔
      if s = 1 then (a : ℝ) < scale x n k else scale x n k < (a : ℝ) := by
  simp [cuts, box]

/-- The ordinary Turing spectrum of names of x. -/
def names (x : Point) : Set Degree := spectrum (cuts x)

theorem Calc.boxed {Z : Oracle} {n k a : ℕ → ℕ}
    (hn : Calc Z n) (hk : Calc Z k) (ha : Calc Z a) :
    Calc Z (fun i => box (n i) (k i) (a i)) :=
  hn.pair (hk.pair ha)

def ask (W : Oracle) (s n k a w : ℕ) := val W (Nat.pair (Nat.pair s (box n k a)) w)

theorem Calc.ask {Z W : Oracle} {s n k a w : ℕ → ℕ}
    (hs : Calc Z s) (hn : Calc Z n) (hk : Calc Z k) (ha : Calc Z a) (hw : Calc Z w)
    (hW : degree W ≤ degree Z) :
    Calc Z (fun i => Cube.ask W (s i) (n i) (k i) (a i) (w i)) :=
  ((hs.pair (hn.boxed hk ha)).pair hw).read hW

theorem answered {x : Point} {W : Oracle} (he : projection W = cuts x) (s n k a : ℕ) :
    (∃ w, ask W s n k a w = 1) ↔
      if s = 1 then (a : ℝ) < scale x n k else scale x n k < (a : ℝ) := by
  rw [← mem_cuts, ← he]
  simp [projection, ask, val]

/-- Every Turing degree occurs in the Hilbert cube, already on its vertices. -/
def vertex (X : Oracle) : Point := fun n =>
  ⟨val X n, by cases h : X n <;> norm_num [val, h]⟩

theorem vertex_names (X : Oracle) : names (vertex X) = Set.Ici (degree X) := by
  ext t
  obtain ⟨Z, rfl⟩ := degree_surjective t
  let u := Calc.input Z
  constructor
  · rintro ⟨W, hw, he⟩
    have hc := u.right.left.ask u.left (.num Z 1) (.num Z 2) u.right.right hw
    have hd := u.right.left.sel (.num Z 1) (.num Z 0)
    apply read_rows (mark := fun i => ask W (l (r i)) (l i) 1 2 (r (r i)))
      (data := fun i => if l (r i) = 1 then 1 else 0) hc hd
    · intro n
      have ha : ∃ w, ask W (val X n) n 1 2 w = 1 := by
        rw [answered he]
        cases h : X n <;> norm_num [scale, vertex, val, h]
      obtain ⟨w, hw'⟩ := ha
      exact ⟨Nat.pair (val X n) w, by simpa only [l_pair, r_pair] using hw'⟩
    · intro n j hj
      simp only [l_pair, r_pair] at hj ⊢
      have ha := (answered he (l j) n 1 2).mp ⟨r j, hj⟩
      by_cases hb : l j = 1 <;> cases h : X n <;>
        simp [hb, h, scale, vertex, val] at ha ⊢ <;> norm_num at ha
  · intro hx
    have hh := (u.left.right.left.read (X := X) hx).mul u.left.right.right.left.four
    have ha := u.left.right.right.right
    have hc := u.left.left.sel (ha.lt hh) (hh.lt ha)
    apply spectrum_of_test hc
    intro i
    simp only [cuts, Set.mem_ofPred_eq, l_pair, vertex, scale]
    by_cases hb : l i = 1 <;> simp [hb] <;> norm_cast

end ContinuousDegrees.Cube
