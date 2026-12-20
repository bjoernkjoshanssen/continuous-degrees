module

public import ContinuousDegrees.Forcing
public import ContinuousDegrees.Structure

/-!
# Cupping by coding along a tree

The even bits of R say which positions are free. The odd bits specify the
values at all other positions. A dense requirement can keep an entire tree
of this form disjoint from the oracles computing a given noncomputable G.
If every row has a free position, the tree also codes any X using R.
-/

@[expose] public section
namespace ContinuousDegrees.Forcing
open OAI.TuringRigidity
open CommonIdeal UniformOracle

def zero : Oracle := fun _ => false

theorem degree_zero : degree zero = ⊥ := rfl

/-- Y lies on the tree determined by R. -/
def Path (R Y : Oracle) : Prop := ∀ i, R (2*i) = false → Y i = R (2*i+1)

def Slots (R : Oracle) : Prop := ∀ n, ∃ k, R (2*Nat.pair n k) = true

def code (R X : Oracle) : Oracle :=
  fun i => if R (2*i) then X (Nat.unpair i).1 else R (2*i+1)

theorem code_path (R X : Oracle) : Path R (code R X) := by
  intro i hi
  simp [code, hi]

theorem code_le {R X Z : Oracle} (hr : degree R ≤ degree Z) (hx : degree X ≤ degree Z) :
    degree (code R X) ≤ degree Z := by
  apply of_reads
  have hd := Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
  have ho := Primrec.succ.comp hd
  have l := Primrec.fst.comp Primrec.unpair
  have r := Primrec.snd.comp Primrec.unpair
  have pf : Primrec (fun i : ℕ => if (Nat.unpair i).1 = 1
      then (Nat.unpair (Nat.unpair i).2).1 else (Nat.unpair (Nat.unpair i).2).2) :=
    Primrec.ite (Primrec.eq.comp l (Primrec.const 1)) (l.comp r) (r.comp r)
  apply (total_comp (total_primrec pf)
    (total_pair (total_comp (reads hr) (total_primrec hd))
      (total_pair (total_comp (reads hx) (total_primrec l))
        (total_comp (reads hr) (total_primrec ho))))).of_eq
  intro i
  cases h : R (2*i) <;> simp [val, code, h]

theorem decode_le {R : Oracle} (hs : Slots R) (X : Oracle) :
    degree X ≤ degree R ⊔ degree (code R X) := by
  let Z := join R (code R X)
  have hr : degree R ≤ degree Z := reduces_join_left _ _
  have hc : degree (code R X) ≤ degree Z := reduces_join_right _ _
  have hd := Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
  apply read_rows (total_comp (reads hr) (total_primrec hd)) (reads hc)
  · intro n
    obtain ⟨k, hk⟩ := hs n
    exact ⟨k, by simp [val, hk]⟩
  · intro n k hk
    have hr' : R (2*Nat.pair n k) = true := by simpa [val] using hk
    simp [val, code, hr']

theorem slots : Typical Slots := by
  let F (n : ℕ) (R : Oracle) := ∃ k, R (2*Nat.pair n k) = true
  refine ⟨ℕ, inferInstance, F, ?_, fun _ h => h⟩
  intro n s
  let m := 2*Nat.pair n s.length
  have hm : s.length ≤ m := by
    have := Nat.right_le_pair n s.length
    unfold m
    omega
  let W : Oracle := fun i => if i < s.length then pad s i else true
  have hw : Extends W s := by
    intro i hi
    simp [W, hi, pad]
  refine ⟨initialWord W (m+1), prefix_of_extends hw (by omega), ?_⟩
  intro R hr
  refine ⟨s.length, ?_⟩
  change R m = true
  rw [hr m (by simp), prefix_getD _ _ _ (by omega)]
  simp [W, Nat.not_lt.mpr hm]

def Miss (G : Oracle) (e : OracleCode) (Y : Oracle) : Prop :=
  OracleCode.eval (oracleFunction (join zero Y)) e ≠ oracleFunction G

/-- A common finite tail after level L suffices to diagonalize at every
node in a finite collection of stems. The tail may be lengthened at each step. -/
theorem common_tail {G : Oracle} (hg : ¬ degree G ≤ ⊥) (e : OracleCode)
    (L : ℕ) (S : Finset (Fin L → Bool)) :
    ∃ (k : ℕ) (W : Oracle), L ≤ k ∧
      ∀ α ∈ S, ∀ Y : Oracle, (∀ i : Fin L, Y i = α i) →
        (∀ i, L ≤ i → i < k → Y i = W i) → Miss G e Y := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨L, zero, le_rfl, by simp⟩
  | @insert α S _ ih =>
    obtain ⟨k, W, hk, hw⟩ := ih
    let U : Oracle := fun i => if hi : i < L then α ⟨i, hi⟩ else W i
    obtain ⟨v, hv, hd⟩ := ConservativeExtension.decide_dense zero G e (initialWord U k)
    have hlen : k ≤ v.length := by simpa using hv.length_le
    have he (i : ℕ) (hi : i < k) : pad v i = U i := by
      have hh := extends_of_prefix hv (pad_extends v) i (by simpa using hi)
      rwa [prefix_getD _ _ _ hi] at hh
    refine ⟨v.length, pad v, hk.trans hlen, ?_⟩
    intro β hβ Y hy ht
    rcases Finset.mem_insert.mp hβ with rfl | hb
    · have hY : Extends Y v := by
        intro i hi
        change Y i = pad v i
        by_cases hil : i < L
        · rw [he i (hil.trans_le hk)]
          simpa [U, hil] using hy ⟨i, hil⟩
        · exact ht i (Nat.le_of_not_lt hil) hi
      intro h
      exact hg (ConservativeExtension.removes_oracle hY hd h)
    · apply hw β hb Y hy
      intro i hil hi
      rw [ht i hil (hi.trans_le hlen), he i hi]
      simp [U, Nat.not_lt.mpr hil]

theorem miss_dense {G : Oracle} (hg : ¬ degree G ≤ ⊥) (e : OracleCode) :
    DenseReq (fun R => ∀ Y, Path R Y → Miss G e Y) := by
  intro s
  obtain ⟨k, W, hk, hw⟩ := common_tail hg e s.length Finset.univ
  let V : Oracle := fun i => if i < s.length then pad s i else join zero W i
  have hv : Extends V s := by
    intro i hi
    simp [V, hi, pad]
  refine ⟨initialWord V (2*k), prefix_of_extends hv (by omega), ?_⟩
  intro R hr Y hy
  apply hw (fun i => Y i) (Finset.mem_univ _) Y (fun _ => rfl)
  intro i hil hi
  have h0 := hr (2*i) (by simp; omega)
  have h1 := hr (2*i+1) (by simp; omega)
  rw [prefix_getD _ _ _ (by omega)] at h0 h1
  have hh : R (2*i) = false := by
    simpa [V, show ¬ 2*i < s.length by omega, zero] using h0
  rw [hy i hh]
  simpa [V, show ¬ 2*i+1 < s.length by omega] using h1

/-- Every path avoids the upper cone of G. -/
def AvoidsCone (G R : Oracle) : Prop := ∀ Y, Path R Y → ¬ degree G ≤ degree Y

theorem avoidsCone {G : Oracle} (hg : ¬ degree G ≤ ⊥) : Typical (AvoidsCone G) := by
  refine ⟨OracleCode, inferInstance, fun e R => ∀ Y, Path R Y → Miss G e Y,
    miss_dense hg, ?_⟩
  intro R h Y hy hle
  have h' : degree G ≤ degree (join zero Y) :=
    hle.trans (show degree Y ≤ degree (join zero Y) from reduces_join_right _ _)
  obtain ⟨e, he⟩ := (OracleCode.turingReducible_iff_exists_code _ _).mp h'
  exact h e Y hy he

theorem cups_of_tree {G R : Oracle} (hs : Slots R) (hm : AvoidsCone G R) :
    Cups (degree G ⊔ degree R) := by
  intro t ht
  obtain ⟨X, rfl⟩ := degree_surjective t
  have hr := le_sup_right.trans ht.le
  have hle := code_le hr (le_refl (degree X))
  refine ⟨degree (code R X), lt_of_le_not_ge hle ?_, le_antisymm (sup_le ht.le hle) ?_⟩
  · intro hx
    exact hm _ (code_path R X) ((le_sup_left.trans ht.le).trans hx)
  · exact (decode_le hs X).trans (sup_le_sup_right le_sup_right _)

end ContinuousDegrees.Forcing
