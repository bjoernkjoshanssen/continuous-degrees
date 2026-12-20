module

public import ContinuousDegrees.Relative

/-!
# Calculations on coded arguments relative to a binary oracle

This file packages closure under a few elementary operations. The bit
convention is 1 for true and 0 for false.
-/

@[expose] public section
namespace ContinuousDegrees.Cube
open OAI.TuringRigidity UniformOracle

def l (i : ℕ) := (Nat.unpair i).1
def r (i : ℕ) := (Nat.unpair i).2

@[simp] theorem l_pair (a b : ℕ) : l (Nat.pair a b) = a := by simp [l]
@[simp] theorem r_pair (a b : ℕ) : r (Nat.pair a b) = b := by simp [r]

def Calc (Z : Oracle) (f : ℕ → ℕ) : Prop := Computes Z f

namespace Calc
variable {Z X : Oracle} {f g h : ℕ → ℕ}

theorem input (Z : Oracle) : Calc Z (fun i => i) := total_primrec Primrec.id
theorem num (Z : Oracle) (a : ℕ) : Calc Z (fun _ => a) := total_primrec (Primrec.const a)

theorem comp (hf : Calc Z f) (hg : Calc Z g) : Calc Z (fun i => f (g i)) :=
  total_comp hf hg

theorem map (hg : Calc Z g) (hf : Primrec f) : Calc Z (fun i => f (g i)) :=
  total_comp (total_primrec hf) hg

theorem pair (hf : Calc Z f) (hg : Calc Z g) : Calc Z (fun i => Nat.pair (f i) (g i)) :=
  total_pair hf hg

theorem left (hf : Calc Z f) : Calc Z (fun i => l (f i)) :=
  hf.map (Primrec.fst.comp Primrec.unpair)

theorem right (hf : Calc Z f) : Calc Z (fun i => r (f i)) :=
  hf.map (Primrec.snd.comp Primrec.unpair)

theorem read (hf : Calc Z f) (hx : degree X ≤ degree Z) :
    Calc Z (fun i => val X (f i)) :=
  total_comp (reads hx) hf

theorem binary (hf : Calc Z f) (hg : Calc Z g) {op : ℕ → ℕ → ℕ} (hop : Primrec₂ op) :
    Calc Z (fun i => op (f i) (g i)) := by
  have p := hop.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
  exact (total_comp (total_primrec p)
    (total_pair (show Computes Z f from hf) (show Computes Z g from hg))).of_eq
      (fun i => by simp)

theorem add (hf : Calc Z f) (hg : Calc Z g) : Calc Z (fun i => f i + g i) :=
  hf.binary hg Primrec.nat_add
theorem sub (hf : Calc Z f) (hg : Calc Z g) : Calc Z (fun i => f i - g i) :=
  hf.binary hg Primrec.nat_sub
theorem mul (hf : Calc Z f) (hg : Calc Z g) : Calc Z (fun i => f i * g i) :=
  hf.binary hg Primrec.nat_mul
theorem mod (hf : Calc Z f) (hg : Calc Z g) : Calc Z (fun i => f i % g i) :=
  hf.binary hg Primrec.nat_mod

theorem four (hf : Calc Z f) : Calc Z (fun i => 4 ^ f i) := by
  have h : Primrec (fun n : ℕ => (4 : ℕ) ^ n) := by
    apply (Primrec.nat_rec₁ 1 (f := fun _ m : ℕ => m * 4)
      (Primrec.nat_mul.comp₂ Primrec₂.right (Primrec₂.const 4))).of_eq
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [ih, pow_succ]
  exact hf.map h

theorem lt (hf : Calc Z f) (hg : Calc Z g) :
    Calc Z (fun i => if f i < g i then 1 else 0) :=
  hf.binary hg (Primrec.ite (Primrec.nat_lt.comp Primrec.fst Primrec.snd)
    (Primrec.const 1) (Primrec.const 0)).to₂

theorem sel (hf : Calc Z f) (hg : Calc Z g) (hh : Calc Z h) :
    Calc Z (fun i => if f i = 1 then g i else h i) := by
  have pl := Primrec.fst.comp Primrec.unpair
  have pr := Primrec.snd.comp Primrec.unpair
  have p : Primrec (fun i => if l i = 1 then l (r i) else r (r i)) :=
    Primrec.ite (Primrec.eq.comp pl (Primrec.const 1)) (pl.comp pr) (pr.comp pr)
  exact (total_comp (total_primrec p) (show Computes Z _ from hf.pair (hg.pair hh))).of_eq
    (fun i => by simp)

end Calc

/-- A computable numeric test of value 1 gives a c.e. set by projection. -/
theorem spectrum_of_test {Z : Oracle} {f : ℕ → ℕ} {A : Set ℕ}
    (hf : Calc Z f) (ha : ∀ i, i ∈ A ↔ ∃ k, f (Nat.pair i k) = 1) :
    degree Z ∈ spectrum A := by
  let W : Oracle := fun i => decide (f i = 1)
  refine ⟨W, of_reads ?_, ?_⟩
  · have hc : Computes Z (fun i => if f i = 1 then 1 else 0) :=
      hf.sel (.num Z 1) (.num Z 0)
    apply hc.of_eq
    intro i
    by_cases h : f i = 1 <;> simp [val, W, h]
  · ext i
    simp [projection, W, ha i]

/-- The first j base-four digits after the cell with index a.
Digits 1 and 2 ensure that an infinite branch stays strictly inside
every cell on the branch. -/
def index (X : Oracle) (a : ℕ) : ℕ → ℕ
  | 0 => a
  | j+1 => index X a j * 4 + (val X j + 1)

theorem index_calc {Z X : Oracle} (hx : degree X ≤ degree Z) :
    Calc Z (fun i => index X (l i) (r i)) := by
  let u := Calc.input Z
  have step := ((u.right.right.mul (.num Z 4)).add
    ((u.right.left.read hx).add (.num Z 1)))
  have hi : Computes Z (fun i => i) := u
  have hs : Computes Z (fun i => r (r i) * 4 + (val X (l (r i)) + 1)) := step
  apply (Nat.RecursiveIn.prec hi hs).of_eq
  intro i
  unfold l r
  cases h : Nat.unpair i with
  | mk a j =>
    simp only [h, Nat.unpair_pair]
    clear h
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [ih, index]
      simp

end ContinuousDegrees.Cube
