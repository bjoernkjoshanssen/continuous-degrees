module

public import ContinuousDegrees

/-!
# The continuous degrees have exactly one order automorphism

The actual quotient witnesses existence. A presentation as specified in
the Challenge induces an order isomorphism from that quotient. Conjugating
along it transfers rigidity, with no restrictions on the automorphism.
-/

@[expose] public section
set_option autoImplicit false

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

theorem canonical : Presents Dr.mk := by
  refine ⟨Dr.mk_surjective, ?_⟩
  intro x y
  simp only [Dr.mk_le_mk, RepReduces, Cube.isName_iff, Names]
  rfl

/-- The specification is inhabited by the quotient under mutual reducibility. -/
theorem exists_presentation :
    ∃ (D : Type) (ord : PartialOrder D) (d : (ℕ → Set.Icc (0 : ℝ) 1) → D),
      @Presents D ord d :=
  ⟨Dr, inferInstance, Dr.mk, canonical⟩

/-- The comparison on representatives determines the whole partial order. -/
noncomputable def presentationIso {D : Type*} [PartialOrder D]
    (d : (ℕ → Set.Icc (0 : ℝ) 1) → D) (hd : Presents d) : Dr ≃o D := by
  have comp (x y : Cube.Point) : d x ≤ d y ↔ Dr.mk x ≤ Dr.mk y :=
    (hd.2 x y).trans (canonical.2 x y).symm
  let f : Dr → D := Quotient.lift d (by
    intro x y h
    have he : Dr.mk x = Dr.mk y := Quotient.sound h
    exact le_antisymm ((comp x y).mpr he.le) ((comp y x).mpr he.ge))
  have order (a b : Dr) : f a ≤ f b ↔ a ≤ b := by
    obtain ⟨x, rfl⟩ := Dr.mk_surjective a
    obtain ⟨y, rfl⟩ := Dr.mk_surjective b
    exact comp x y
  apply OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff f order)
  intro b
  obtain ⟨x, rfl⟩ := hd.1 b
  exact ⟨Dr.mk x, rfl⟩

/-- Every order automorphism of the continuous degrees is the identity.
Equivalently, their full automorphism group has cardinality one. -/
theorem rigidity {D : Type*} [PartialOrder D] (d : (ℕ → Set.Icc (0 : ℝ) 1) → D)
    (hd : Presents d) :
    (∀ π : D ≃o D, π = OrderIso.refl D) ∧ Cardinal.mk (D ≃o D) = 1 := by
  let e := presentationIso d hd
  have h : ∀ π : D ≃o D, π = OrderIso.refl D := by
    intro π
    apply DFunLike.ext
    intro b
    obtain ⟨a, rfl⟩ := e.surjective b
    apply e.symm.injective
    exact (ContinuousDegrees.fixed ((e.trans π).trans e.symm) a).trans
      (e.symm_apply_apply a).symm
  let _ : Subsingleton (D ≃o D) := ⟨fun π σ => (h π).trans (h σ).symm⟩
  let _ : Nonempty (D ≃o D) := ⟨OrderIso.refl D⟩
  exact ⟨h, Cardinal.mk_eq_one _⟩

end ContinuousDegrees.Palomar
