module

public import ContinuousDegrees.Cells

/-!
# Almost totality, directly on the Hilbert cube

When X is not below the degree of x, no coordinate of x can equal any
of the thresholds coded by X. The comparison oracle Y therefore exists,
is computable in any name of x together with X, and recovers a name of x.
-/

@[expose] public section
namespace ContinuousDegrees.Cube
open OAI.TuringRigidity

def Compares (x : Point) (X Y : Oracle) : Prop :=
  ∀ b, (Y b = true ↔ Above X (r (r b)) (scale x (l b) (l (r b)))) ∧
    (Y b = false ↔ Below X (r (r b)) (scale x (l b) (l (r b))))

variable {x : Point} {X Y : Oracle}

theorem comparisons (hx : ¬ names x ⊆ Set.Ici (degree X)) : ∃ Y, Compares x X Y := by
  classical
  let Y : Oracle := fun b => decide (Above X (r (r b)) (scale x (l b) (l (r b))))
  refine ⟨Y, ?_⟩
  intro b
  simp only [Y, decide_eq_true_eq, decide_eq_false_iff_not, true_and]
  constructor
  · intro hn
    by_contra hb
    apply hx
    apply trapped_reads (a := r (r b)) (n := l b) (k := l (r b))
    intro j
    exact ⟨le_of_not_gt (fun h => hb ⟨j, h⟩), le_of_not_gt (fun h => hn ⟨j, h⟩)⟩
  · exact fun hb ha => disjoint ha hb

theorem Compares.test (h : Compares x X Y) {W : Oracle} (he : projection W = cuts x)
    (b s : ℕ) :
    val Y b = (if s = 1 then 1 else 0) ↔
      ∃ j w, ask W s (l b) (l (r b) + j)
        (index X (r (r b)) j + (if s = 1 then 1 else 0)) w = 1 := by
  by_cases hs : s = 1
  · simp [answered he, hs, val, (h b).1, Above, scale_add]
  · simp [answered he, hs, val, (h b).2, Below, scale_add]

theorem Calc.rows {Z V : Oracle} {mark data : ℕ → ℕ}
    (hm : Calc Z mark) (hd : Calc Z data)
    (hex : ∀ n, ∃ k, mark (Nat.pair n k) = 1)
    (hs : ∀ n k, mark (Nat.pair n k) = 1 → data (Nat.pair n k) = val V n) :
    degree V ≤ degree Z :=
  read_rows hm hd hex hs

theorem Compares.read (h : Compares x X Y) {Z : Oracle}
    (hx : degree Z ∈ names x) (ht : degree X ≤ degree Z) : degree Y ≤ degree Z := by
  obtain ⟨W, hw, he⟩ := hx
  let u := Calc.input Z
  have digit := u.right.left.sel (.num Z 1) (.num Z 0)
  have idx : Calc Z (fun i => index X (r (r (l i))) (l (r (r i)))) := by
    have hi := (index_calc ht).comp (u.left.right.right.pair u.right.right.left)
    simpa only [l_pair, r_pair] using hi
  have mark := u.right.left.ask u.left.left
    (u.left.right.left.add u.right.right.left) (idx.add digit) u.right.right.right hw
  apply mark.rows digit
  · intro b
    have hb : val Y b = (if val Y b = 1 then 1 else 0) := by
      cases hY : Y b <;> simp [val, hY]
    obtain ⟨j, w, hw'⟩ := (h.test he b (val Y b)).mp hb
    exact ⟨Nat.pair (val Y b) (Nat.pair j w), by simpa only [l_pair, r_pair] using hw'⟩
  · intro b p hp
    simp only [l_pair, r_pair] at hp ⊢
    exact ((h.test he b (l p)).mpr ⟨_, _, hp⟩).symm

theorem Compares.bounds (h : Compares x X Y) (n k a : ℕ) :
    (Y (box n k a) = true → (a : ℝ) < scale x n k) ∧
    (Y (box n k a) = false → scale x n k < (a : ℝ) + 1) := by
  have hc := h (box n k a)
  simp only [box, l_pair, r_pair] at hc ⊢
  constructor
  · intro ht
    exact lt_of_not_ge fun hle => disjoint (hc.1.mp ht) (below_of_le hle)
  · intro hf
    exact lt_of_not_ge fun hle => disjoint (above_of_le hle) (hc.2.mp hf)

theorem gap {z y : ℝ} (h : z < y) : ∃ j : ℕ, z * 4^j + 1 < y * 4^j := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / (y-z)) (show (1:ℝ) < 4 by norm_num)
  have hp := (div_lt_iff₀ (sub_pos.mpr h)).mp hj
  exact ⟨j, by linarith⟩

theorem Compares.lower (h : Compares x X Y) (n k a : ℕ) :
    (a : ℝ) < scale x n k ↔ ∃ j, Y (box n (k+j) (a * 4^j)) = true := by
  constructor
  · intro ha
    obtain ⟨j, hj⟩ := gap ha
    refine ⟨j, ?_⟩
    by_contra hf
    simp at hf
    have hu := (h.bounds _ _ _).2 hf
    rw [scale_add] at hu
    push_cast at hu
    linarith
  · rintro ⟨j, hj⟩
    have hu := (h.bounds _ _ _).1 hj
    rw [scale_add] at hu
    push_cast at hu
    exact (mul_lt_mul_iff_left₀ (by positivity : (0:ℝ) < 4^j)).mp hu

theorem Compares.upper (h : Compares x X Y) (n k a : ℕ) :
    scale x n k < (a : ℝ) ↔
      ∃ j, 0 < a ∧ Y (box n (k+j) (a * 4^j - 1)) = false := by
  constructor
  · intro ha
    have hp : 0 < a := by exact_mod_cast (scale_nonneg x n k).trans_lt ha
    obtain ⟨j, hj⟩ := gap ha
    refine ⟨j, hp, ?_⟩
    by_contra ht
    simp at ht
    have hu := (h.bounds _ _ _).1 ht
    rw [scale_add, Nat.cast_sub (show 1 ≤ a * 4^j from Nat.one_le_iff_ne_zero.mpr (by positivity))] at hu
    push_cast at hu
    linarith
  · rintro ⟨j, hp, hj⟩
    have hu := (h.bounds _ _ _).2 hj
    rw [scale_add, Nat.cast_sub (show 1 ≤ a * 4^j from Nat.one_le_iff_ne_zero.mpr (by positivity))] at hu
    push_cast at hu
    apply (mul_lt_mul_iff_left₀ (by positivity : (0:ℝ) < 4^j)).mp
    linarith

theorem Compares.names (h : Compares x X Y) : degree Y ∈ Cube.names x := by
  let u := Calc.input Y
  have a := u.left.right.right.right
  have p := a.mul u.right.four
  have lvl := u.left.right.right.left.add u.right
  have lo := (u.left.right.left.boxed lvl p).read (le_refl (degree Y))
  have hi := (u.left.right.left.boxed lvl (p.sub (.num Y 1))).read (le_refl (degree Y))
  have check := u.left.left.sel lo (((Calc.num Y 0).lt a).sel
    (hi.sel (.num Y 0) (.num Y 1)) (.num Y 0))
  apply spectrum_of_test check
  intro i
  simp only [cuts, Set.mem_ofPred_eq, l_pair, r_pair]
  by_cases hb : l i = 1
  · simp [hb, h.lower, val]
  · by_cases hz : r (r (r i)) = 0
    · simp [hb, hz, scale_nonneg]
    · simp [hb, h.upper, val, Nat.pos_of_ne_zero hz]

/-- Joining a point with a total degree missing below it produces a
principal spectrum. This proves the needed direction of almost totality. -/
theorem almost_total (x : Point) (t : Degree) (ht : ¬ names x ⊆ Set.Ici t) :
    ∃ u : Degree, names x ∩ Set.Ici t = Set.Ici u := by
  obtain ⟨X, rfl⟩ := degree_surjective t
  obtain ⟨Y, h⟩ := comparisons ht
  refine ⟨degree X ⊔ degree Y, ?_⟩
  ext s
  obtain ⟨Z, rfl⟩ := degree_surjective s
  change (degree Z ∈ names x ∧ degree X ≤ degree Z) ↔ degree X ⊔ degree Y ≤ degree Z
  rw [sup_le_iff]
  exact ⟨fun hz => ⟨hz.2, h.read hz.1 hz.2⟩, fun hz => ⟨spectrum_up h.names hz.2, hz.1⟩⟩

end ContinuousDegrees.Cube
