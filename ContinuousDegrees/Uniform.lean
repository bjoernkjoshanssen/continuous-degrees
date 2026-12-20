module

public import ContinuousDegrees.Calculations

/-!
# Uniform oracle computations

Uniform Q F means that one and the same program computes F i from Q i
for all i. No index for i is supplied to the program.
-/

@[expose] public section
namespace ContinuousDegrees
open OAI.TuringRigidity ContinuousDegrees.Cube

abbrev Baire := ℕ → ℕ

def lift (f : Baire) : ℕ →. ℕ := fun n => Part.some (f n)

def Uniform {ι : Type} (Q F : ι → Baire) : Prop :=
  ∃ e : OracleCode, ∀ i, OracleCode.eval (lift (Q i)) e = lift (F i)

open Classical in
noncomputable def flag (p : Prop) : ℕ := if p then 1 else 0

@[simp] theorem flag_one (p : Prop) : flag p = 1 ↔ p := by
  by_cases h : p <;> simp [flag, h]

namespace Uniform
open OracleCode UniformOracle
variable {ι : Type} {Q F G H : ι → Baire}

/-- Substitute a program for each use of the oracle. -/
def plug (d : OracleCode) : OracleCode → OracleCode
  | .zero => .zero
  | .succ => .succ
  | .left => .left
  | .right => .right
  | .query => d
  | .pair p q => .pair (plug d p) (plug d q)
  | .comp p q => .comp (plug d p) (plug d q)
  | .prec p q => .prec (plug d p) (plug d q)
  | .find p => .find (plug d p)

theorem plug_eval (g : ℕ →. ℕ) (d p : OracleCode) :
    eval g (plug d p) = eval (eval g d) p := by
  induction p <;> simp_all only [plug, eval] <;> rfl

theorem trans (hf : Uniform Q F) (hg : Uniform F G) : Uniform Q G := by
  obtain ⟨d, hd⟩ := hf
  obtain ⟨e, he⟩ := hg
  exact ⟨plug d e, fun i => by rw [plug_eval, hd, he]⟩

theorem query (Q : ι → Baire) : Uniform Q Q := ⟨.query, fun _ => rfl⟩

theorem closed (Q : ι → Baire) {f : Baire}
    (hf : Nat.RecursiveIn {fun _ => Part.some 0} (lift f)) :
    Uniform Q (fun _ => f) := by
  obtain ⟨e, he⟩ := exists_code hf
  exact ⟨plug .zero e, fun _ => by rw [plug_eval]; exact he⟩

theorem prim (Q : ι → Baire) {f : Baire} (hf : Primrec f) :
    Uniform Q (fun _ => f) :=
  closed Q (total_primrec hf)

theorem input (Q : ι → Baire) : Uniform Q (fun _ i => i) := prim Q Primrec.id
theorem num (Q : ι → Baire) (n : ℕ) : Uniform Q (fun _ _ => n) := prim Q (Primrec.const n)

theorem congr (hf : Uniform Q F) (h : ∀ i n, F i n = G i n) : Uniform Q G :=
  (show F = G from funext fun i => funext (h i)) ▸ hf

theorem pair (hf : Uniform Q F) (hg : Uniform Q G) :
    Uniform Q (fun i n => Nat.pair (F i n) (G i n)) := by
  obtain ⟨d, hd⟩ := hf
  obtain ⟨e, he⟩ := hg
  refine ⟨.pair d e, ?_⟩
  intro i
  funext n
  simp [eval, hd, he, lift, Seq.seq]

theorem comp (hf : Uniform Q F) (hg : Uniform Q G) :
    Uniform Q (fun i n => F i (G i n)) := by
  obtain ⟨d, hd⟩ := hf
  obtain ⟨e, he⟩ := hg
  refine ⟨.comp d e, ?_⟩
  intro i
  funext n
  simp only [eval, hd, he]
  exact Part.bind_some (G i n) (fun k => Part.some (F i k))

theorem map (hf : Uniform Q F) {g : Baire} (hg : Primrec g) :
    Uniform Q (fun i n => g (F i n)) := (prim Q hg).comp hf

theorem left (hf : Uniform Q F) : Uniform Q (fun i n => l (F i n)) :=
  hf.map (Primrec.fst.comp Primrec.unpair)

theorem right (hf : Uniform Q F) : Uniform Q (fun i n => r (F i n)) :=
  hf.map (Primrec.snd.comp Primrec.unpair)

theorem binary (hf : Uniform Q F) (hg : Uniform Q G) {op : ℕ → ℕ → ℕ} (hop : Primrec₂ op) :
    Uniform Q (fun i n => op (F i n) (G i n)) := by
  have p := hop.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
  exact ((hf.pair hg).map p).congr (fun _ _ => by simp)

theorem add (hf : Uniform Q F) (hg : Uniform Q G) :
    Uniform Q (fun i n => F i n + G i n) := hf.binary hg Primrec.nat_add

theorem mul (hf : Uniform Q F) (hg : Uniform Q G) :
    Uniform Q (fun i n => F i n * G i n) := hf.binary hg Primrec.nat_mul

theorem sub (hf : Uniform Q F) (hg : Uniform Q G) :
    Uniform Q (fun i n => F i n - G i n) := hf.binary hg Primrec.nat_sub

theorem four (hf : Uniform Q F) : Uniform Q (fun i n => 4 ^ F i n) :=
  (closed Q (f := fun n => 4^n) (Calc.input (fun _ => false)).four).comp hf

theorem lt (hf : Uniform Q F) (hg : Uniform Q G) :
    Uniform Q (fun i n => if F i n < G i n then 1 else 0) :=
  hf.binary hg (Primrec.ite (Primrec.nat_lt.comp Primrec.fst Primrec.snd)
    (Primrec.const 1) (Primrec.const 0)).to₂

theorem sel (hf : Uniform Q F) (hg : Uniform Q G) (hh : Uniform Q H) :
    Uniform Q (fun i n => if F i n = 1 then G i n else H i n) := by
  have pl := Primrec.fst.comp Primrec.unpair
  have pr := Primrec.snd.comp Primrec.unpair
  have p : Primrec (fun i => if l i = 1 then l (r i) else r (r i)) :=
    Primrec.ite (Primrec.eq.comp pl (Primrec.const 1)) (pl.comp pr) (pr.comp pr)
  exact ((hf.pair (hg.pair hh)).map p).congr (fun _ _ => by simp)

theorem search (hf : Uniform Q F) (h : ∀ i n, ∃ k, F i (Nat.pair n k) = 1) :
    ∃ G, Uniform Q G ∧ ∀ i n, F i (Nat.pair n (G i n)) = 1 := by
  classical
  obtain ⟨e, he⟩ := hf.sel (.num Q 0) (.num Q 1)
  refine ⟨fun i n => Nat.find (h i n), ⟨.find e, ?_⟩, fun i n => Nat.find_spec (h i n)⟩
  intro i
  funext n
  rw [eval, he]
  apply Part.eq_some_iff.mpr
  apply Nat.mem_rfind.mpr
  constructor
  · simp [lift, Nat.find_spec (h i n)]
  · intro k hk
    simp [lift, Nat.find_min (h i n) hk]

/-- Bounded existential tests on the second coordinate of a paired input. -/
theorem any (hf : Uniform Q F) (hg : Uniform Q G) :
    Uniform Q (fun i n => flag (∃ k < G i n, F i (Nat.pair n k) = 1)) := by
  let u := input Q
  have step := (hf.comp (u.left.pair u.right.left)).sel (.num Q 1) u.right.right
  obtain ⟨e, he⟩ := step
  have hrec : Uniform Q (fun i b => flag (∃ k < r b, F i (Nat.pair (l b) k) = 1)) := by
    refine ⟨.prec .zero e, ?_⟩
    intro i
    funext b
    simp only [eval, he, lift, l, r]
    cases h : Nat.unpair b with
    | mk n j =>
      simp only [Nat.unpair_pair]
      clear h
      induction j with
      | zero => simp [flag]; rfl
      | succ j ih =>
        have eq : (∃ k < j+1, F i (Nat.pair n k) = 1) ↔
            F i (Nat.pair n j) = 1 ∨ ∃ k < j, F i (Nat.pair n k) = 1 := by
          constructor
          · rintro ⟨k, hk, hh⟩
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
            · exact Or.inr ⟨k, hlt, hh⟩
            · exact Or.inl hh
          · rintro (hh | ⟨k, hk, hh⟩)
            · exact ⟨j, by omega, hh⟩
            · exact ⟨k, by omega, hh⟩
        simp only [ih, eq]
        by_cases ht : F i (Nat.pair n j) = 1 <;> simp [flag, ht]
  exact (hrec.comp (u.pair hg)).congr (fun _ _ => by simp)

end Uniform
end ContinuousDegrees
