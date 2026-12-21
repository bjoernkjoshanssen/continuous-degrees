module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Computability.Partrec
public import Mathlib.Order.Hom.Basic
public import Mathlib.SetTheory.Cardinal.Defs

/-!
# Rigidity of Miller's continuous degrees

A point of the Hilbert cube is a sequence of reals in the unit interval.
One point reduces to a second if a single oracle program converts every
fast name of the second into a fast name of the first. Identify points
which reduce to one another. Every bijection of the resulting degrees
that preserves and reflects the order fixes each degree.

This is the Hilbert-cube presentation of Miller (2004), Proposition 3.5.
The statement gives the oracle model explicitly. `Nat.pair` codes two
natural numbers, `Part` allows divergence and `Nat.rfind` implements
unbounded search. There are no regularity or invariance assumptions on
the automorphism beyond being an order isomorphism.
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.TuringRigidity

-- Oracle syntax and semantics from OpenAI's DegreeRigidity via tt-auto.
-- Reproduced under Apache-2.0, with the unrelated encoding machinery omitted.
inductive OracleCode where
  | zero | succ | left | right | query
  | pair : OracleCode → OracleCode → OracleCode
  | comp : OracleCode → OracleCode → OracleCode
  | prec : OracleCode → OracleCode → OracleCode
  | find : OracleCode → OracleCode

namespace OracleCode

def eval (g : ℕ →. ℕ) : OracleCode → ℕ →. ℕ
  | .zero => fun _ => 0
  | .succ => Nat.succ
  | .left => fun n => (Nat.unpair n).1
  | .right => fun n => (Nat.unpair n).2
  | .query => g
  | .pair c d => fun n => Nat.pair <$> eval g c n <*> eval g d n
  | .comp c d => fun n => eval g d n >>= eval g c
  | .prec c d => fun p =>
      let (a, n) := Nat.unpair p
      n.rec (eval g c a) fun y ih => do
        let i ← ih
        eval g d (Nat.pair a (Nat.pair y i))
  | .find c => fun a =>
      Nat.rfind fun n => (fun m => m = 0) <$> eval g c (Nat.pair a n)

end OracleCode
end OAI.TuringRigidity

namespace ContinuousDegrees.Palomar

open OAI.TuringRigidity

/-- A fast name supplies, at coordinate n and precision k, a numerator
for the denominator 4^k. Different names of one point are allowed. -/
def Names (p : ℕ → ℕ) (x : ℕ → Set.Icc (0 : ℝ) 1) : Prop :=
  ∀ n k : ℕ, |(x n).val - (p (Nat.pair n k) : ℝ) / 4^k| < 1 / 4^k

/-- The map d presents the continuous degrees. It is onto and its order
on points is exactly uniform reducibility on their fast names. The program
can depend on x and y but must work on every name p of y. -/
def Presents {D : Type*} [PartialOrder D] (d : (ℕ → Set.Icc (0 : ℝ) 1) → D) : Prop :=
  Function.Surjective d ∧ ∀ x y, d x ≤ d y ↔
    ∃ e : OracleCode, ∀ p : ℕ → ℕ, Names p y →
      ∃ q : ℕ → ℕ, OracleCode.eval (fun j => Part.some (p j)) e =
        (fun j => Part.some (q j)) ∧ Names q x

/-- The specification is inhabited by the quotient under mutual reducibility. -/
theorem exists_presentation :
    ∃ (D : Type) (ord : PartialOrder D) (d : (ℕ → Set.Icc (0 : ℝ) 1) → D),
      @Presents D ord d := by
  sorry

/-- Every order automorphism of the continuous degrees is the identity.
Equivalently, their full automorphism group has cardinality one. -/
theorem rigidity {D : Type*} [PartialOrder D] (d : (ℕ → Set.Icc (0 : ℝ) 1) → D)
    (hd : Presents d) :
    (∀ π : D ≃o D, π = OrderIso.refl D) ∧ Cardinal.mk (D ≃o D) = 1 := by
  sorry

end ContinuousDegrees.Palomar
