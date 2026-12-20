module

public import ContinuousDegrees.Uniform
public import ContinuousDegrees.Cuts
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Fast names and strict cuts

A name gives dyadic approximations with error strictly less than 4^(-k)
at each coordinate and precision k. Both conversions between names and
enumerations of strict cuts are uniform in the input.
-/

@[expose] public section
namespace ContinuousDegrees

open OAI.TuringRigidity

/-- Convert a uniform numerical test to binary relations whose projections
are the desired sets. -/
theorem Uniform.project {ι : Type} {Q F : ι → Baire} (hf : Uniform Q F) {A : Set ℕ}
    (ha : ∀ i n, n ∈ A ↔ ∃ k, F i (Nat.pair n k) = 1) :
    ∃ W : ι → Oracle, Uniform Q (fun i => val (W i)) ∧ ∀ i, projection (W i) = A := by
  let W : ι → Oracle := fun i n => decide (F i n = 1)
  refine ⟨W, ?_, ?_⟩
  · apply (hf.sel (.num Q 1) (.num Q 0)).congr
    intro i n
    by_cases h : F i n = 1 <;> simp [val, W, h]
  · intro i
    ext n
    simp [projection, W, ha i n]

namespace Cube

/-- The value p(⟨n,k⟩) is the numerator of an approximation to x(n)
with denominator 4^k and error less than one unit in the last place. -/
def IsName (x : Point) (p : Baire) : Prop :=
  ∀ n k, |scale x n k - (p (Nat.pair n k) : ℝ)| < 1

theorem isName_iff (x : Point) (p : Baire) :
    IsName x p ↔ ∀ n k,
      |(x n).val - (p (Nat.pair n k) : ℝ) / 4^k| < 1 / 4^k := by
  unfold IsName
  refine forall_congr' fun n => forall_congr' fun k => ?_
  have h : (0:ℝ) < 4^k := by positivity
  rw [lt_div_iff₀ h, ← abs_of_pos h, ← abs_mul, abs_of_pos h, sub_mul, div_mul_cancel₀ _ h.ne']
  rfl

theorem name_exists (x : Point) : ∃ p, IsName x p := by
  refine ⟨fun i => ⌊scale x (l i) (r i)⌋₊, ?_⟩
  intro n k
  simp only [l_pair, r_pair, abs_lt]
  constructor <;> linarith [Nat.floor_le (scale_nonneg x n k), Nat.lt_floor_add_one (scale x n k)]

variable {x : Point} {ι : Type}

/-- Find a dyadic approximation by waiting for compatible lower and upper
bounds. When the numerator is zero, nonnegativity supplies the lower bound. -/
theorem name_from_cuts {W : ι → Oracle} (hw : ∀ i, projection (W i) = cuts x) :
    ∃ P : ι → Baire, Uniform (fun i => val (W i)) P ∧ ∀ i, IsName x (P i) := by
  let Q i := val (W i)
  let u := Uniform.input Q
  have n := u.left.left
  have k := u.left.right
  have a := u.right.left
  have lo := (Uniform.query Q).comp (((Uniform.num Q 1).pair
    (n.pair (k.pair (a.sub (.num Q 1))))).pair u.right.right.left)
  have hi := (Uniform.query Q).comp (((Uniform.num Q 0).pair
    (n.pair (k.pair (a.add (.num Q 1))))).pair u.right.right.right)
  have test := ((Uniform.num Q 0).lt a).sel (lo.sel hi (.num Q 0)) hi
  let F (i : ι) (b : ℕ) :=
    let v := l (r b)
    let low := ask (W i) 1 (l (l b)) (r (l b)) (v-1) (l (r (r b)))
    let high := ask (W i) 0 (l (l b)) (r (l b)) (v+1) (r (r (r b)))
    if (if 0 < v then 1 else 0) = 1 then (if low = 1 then high else 0) else high
  have hf : Uniform Q F := test
  have iff_bound (i : ι) (b m : ℕ) :
      (∃ d e, F i (Nat.pair b (Nat.pair m (Nat.pair d e))) = 1) ↔
        |scale x (l b) (r b) - (m : ℝ)| < 1 := by
    cases m with
    | zero =>
      simp only [F, l_pair, r_pair, lt_self_iff_false, ite_false, zero_ne_one,
        exists_const, answered (hw i)]
      simp [abs_of_nonneg (scale_nonneg x _ _)]
    | succ m =>
      have low := answered (hw i) 1 (l b) (r b) m
      have high := answered (hw i) 0 (l b) (r b) (m+1+1)
      simp only [F, l_pair, r_pair, Nat.succ_pos, ite_true, Nat.add_sub_cancel]
      rw [abs_lt]
      simp only [ite_true, zero_ne_one, ite_false, Nat.cast_add, Nat.cast_one] at low high
      constructor
      · rintro ⟨d, e, ht⟩
        split at ht
        next hd =>
          have hl := low.mp ⟨d, hd⟩
          have hh := high.mp ⟨e, ht⟩
          push_cast
          constructor <;> linarith
        next => contradiction
      · intro hb
        push_cast at hb
        obtain ⟨d, hd⟩ := low.mpr (by linarith)
        obtain ⟨e, he⟩ := high.mpr (by linarith)
        exact ⟨d, e, by simp [hd, he]⟩
  have exists_good (i : ι) (b : ℕ) : ∃ m, F i (Nat.pair b m) = 1 := by
    obtain ⟨p, hp⟩ := name_exists x
    obtain ⟨d, e, he⟩ := (iff_bound i b _).mpr (hp (l b) (r b))
    exact ⟨_, he⟩
  obtain ⟨g, hg, he⟩ := hf.search exists_good
  refine ⟨_, hg.left, ?_⟩
  intro i n k
  have h := (iff_bound i (Nat.pair n k) (l (g i (Nat.pair n k)))).mp
    ⟨l (r (g i (Nat.pair n k))), r (r (g i (Nat.pair n k))),
      by simpa [l, r] using he i (Nat.pair n k)⟩
  simpa only [l_pair, r_pair] using h

theorem gap_two {a b : ℝ} (h : a < b) : ∃ j : ℕ, a * 4^j + 2 < b * 4^j := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (2 / (b-a)) (show (1:ℝ) < 4 by norm_num)
  have hp := (div_lt_iff₀ (sub_pos.mpr h)).mp hj
  exact ⟨j, by linarith⟩

/-- An approximation finer than a strict gap eventually verifies the gap. -/
theorem cuts_from_name {P : ι → Baire} (hp : ∀ i, IsName x (P i)) :
    ∃ W : ι → Oracle, Uniform P (fun i => val (W i)) ∧ ∀ i, projection (W i) = cuts x := by
  let u := Uniform.input P
  have a := u.left.right.right.right.mul u.right.four
  have p := (Uniform.query P).comp (u.left.right.left.pair
    (u.left.right.right.left.add u.right))
  have test := u.left.left.sel ((a.add (.num P 1)).lt p) ((p.add (.num P 1)).lt a)
  apply test.project
  intro i b
  let n := l (r b)
  let k := l (r (r b))
  let m := r (r (r b))
  have h (j : ℕ) :
      (P i (Nat.pair n (k+j)) : ℝ) < scale x n k * 4 ^ j + 1 ∧
      scale x n k * 4 ^ j < (P i (Nat.pair n (k+j)) : ℝ) + 1 := by
    have hh := abs_lt.mp (hp i n (k+j))
    rw [scale_add] at hh
    constructor <;> linarith
  simp only [cuts, Set.mem_ofPred_eq, l_pair, r_pair]
  by_cases hs : l b = 1
  · simp only [hs, ite_true, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
    constructor
    · intro ha
      obtain ⟨j, hj⟩ := gap_two (show (m : ℝ) < scale x n k from ha)
      refine ⟨j, ?_⟩
      have hh : (m : ℝ) * 4^j + 1 < (P i (Nat.pair n (k+j)) : ℝ) := by linarith [h j]
      exact_mod_cast hh
    · rintro ⟨j, hj⟩
      have hh : (m : ℝ) * 4^j + 1 < (P i (Nat.pair n (k+j)) : ℝ) := by exact_mod_cast hj
      apply (mul_lt_mul_iff_left₀ (by positivity : (0:ℝ) < 4^j)).mp
      change (m : ℝ) * 4 ^ j < scale x n k * 4 ^ j
      linarith [h j]
  · simp only [hs, ite_false, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
    constructor
    · intro ha
      obtain ⟨j, hj⟩ := gap_two (show scale x n k < (m : ℝ) from ha)
      refine ⟨j, ?_⟩
      have hh : (P i (Nat.pair n (k+j)) : ℝ) + 1 < (m : ℝ) * 4^j := by linarith [h j]
      exact_mod_cast hh
    · rintro ⟨j, hj⟩
      have hh : (P i (Nat.pair n (k+j)) : ℝ) + 1 < (m : ℝ) * 4^j := by exact_mod_cast hj
      apply (mul_lt_mul_iff_left₀ (by positivity : (0:ℝ) < 4^j)).mp
      change scale x n k * 4 ^ j < (m : ℝ) * 4 ^ j
      linarith [h j]

end Cube
end ContinuousDegrees
