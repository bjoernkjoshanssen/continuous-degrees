module

public import ContinuousDegrees.Spectrum
public import OAI.Computability.DegreeRigidity.SetModels.ConservativeExtension
public import OAI.Computability.DegreeRigidity.Representation.CommonIdealSelection

/-!
# Preserving failures of relative enumerability

A finite oracle extension can force an error in any proposed enumeration of
a set that is not c.e. in the ground oracle. The key step is to enumerate
all possible positive answers using just that ground oracle.
-/

@[expose] public section
namespace ContinuousDegrees.Forcing
open OAI.TuringRigidity
open CommonIdeal Encodable UniformOracle

/-- Every finite word can be extended to force P. -/
def DenseReq (P : Oracle → Prop) : Prop :=
  ∀ s : List Bool, ∃ t, s <+: t ∧ ∀ G, Extends G t → P G

/-- P follows from meeting countably many dense requirements. -/
def Typical (P : Oracle → Prop) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (F : ι → Oracle → Prop),
    (∀ i, DenseReq (F i)) ∧ ∀ G, (∀ i, F i G) → P G

variable {P Q : Oracle → Prop}

theorem Typical.and (hp : Typical P) (hq : Typical Q) :
    Typical (fun G => P G ∧ Q G) := by
  obtain ⟨ι, hi, F, hf, hp⟩ := hp
  obtain ⟨κ, hk, H, hh, hq⟩ := hq
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim F H, ?_, ?_⟩
  · rintro (i | j)
    · exact hf i
    · exact hh j
  · intro G h
    exact ⟨hp G (fun i => h (.inl i)), hq G (fun j => h (.inr j))⟩

theorem Typical.exists_oracle (hp : Typical P) : ∃ G, P G := by
  obtain ⟨ι, hi, F, hf, hp⟩ := hp
  obtain ⟨G,hG⟩ := ConservativeExtension.meets_countable
    (fun i s => ∀ X, Extends X s → F i X) hf
  refine ⟨G, hp G ?_⟩
  intro i
  obtain ⟨s, hs, h⟩ := hG i
  exact h G hs

theorem diagonal (Z : Oracle) : Typical (fun G => ¬ degree G ≤ degree Z) := by
  let F (e : OracleCode) (G : Oracle) :=
    OracleCode.eval (oracleFunction Z) e ≠ oracleFunction G
  refine ⟨OracleCode, inferInstance, F, ?_, ?_⟩
  · intro e s
    obtain ⟨t, ht, n, hn, hne⟩ := ConservativeExtension.diagonal_dense Z e s
    refine ⟨t, ht, ?_⟩
    intro G hG he
    apply hne
    rw [he]
    change Part.some (bit (G n)) = _
    rw [hG n hn]
  · intro G h hle
    obtain ⟨e, he⟩ := (OracleCode.turingReducible_iff_exists_code _ _).mp hle
    exact h e he

/-- Possible outputs of the projected computation over a fixed stem. -/
def possible (Z : Oracle) (e : OracleCode) (s : List Bool) : Set ℕ :=
  {n | ∃ k t, s <+: t ∧ 1 ∈ run Z e t (Nat.pair n k)}

theorem possible_ce (Z : Oracle) (e : OracleCode) (s : List Bool) :
    degree Z ∈ spectrum (possible Z e s) := by
  obtain ⟨d, hd⟩ := finiteRun_code e s
  have trial (n : ℕ) :
      (∃ t, s <+: t ∧ 1 ∈ run Z e t n) ↔ ∃ z, searchTrial Z d n z = some 1 := by
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, he⟩
      obtain ⟨c, hc⟩ := BorelGeneric.word_surjective w
      rw [← hc] at he
      obtain ⟨m, hm⟩ := (finiteRun_approximates Z e s c n).2 1 he
      have hfin := hm m le_rfl
      dsimp only at hfin
      rw [← hd] at hfin
      obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hfin
      exact ⟨Nat.pair m (Nat.pair c k), by simpa [searchTrial] using hk⟩
    · rintro ⟨z, hz⟩
      have hfin := Nat.Partrec.Code.evaln_sound (show 1 ∈ searchTrial Z d n z from hz)
      rw [hd] at hfin
      exact ⟨_, List.prefix_append _ _, (finiteRun_approximates Z e s
        (Nat.unpair (Nat.unpair z).2).1 n).1 (Nat.unpair z).1 1 hfin⟩
  let f (i : ℕ) := Nat.pair (Nat.pair (Nat.unpair i).1 (Nat.unpair (Nat.unpair i).2).1)
    (Nat.unpair (Nat.unpair i).2).2
  let W : Oracle := fun i => decide (encode (searchTrial Z d (Nat.unpair (f i)).1
    (Nat.unpair (f i)).2) = encode (some 1 : Option ℕ))
  refine ⟨W, ?_, ?_⟩
  · have l := Primrec.fst.comp Primrec.unpair
    have r := Primrec.snd.comp Primrec.unpair
    have hf : Primrec f := Primrec₂.natPair.comp
      (Primrec₂.natPair.comp l (l.comp r)) (r.comp r)
    have pf : Primrec (fun i : ℕ => if i = encode (some 1 : Option ℕ) then 1 else 0) :=
      Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const _))
        (Primrec.const 1) (Primrec.const 0)
    apply of_reads
    apply (total_comp (total_primrec pf)
      (total_comp (searchTrial_recursive Z d) (total_primrec hf))).of_eq
    intro i
    simp only [val, W, decide_eq_true_eq]
  · ext n
    change (∃ j, W (Nat.pair n j) = true) ↔ ∃ k t, s <+: t ∧ 1 ∈ run Z e t (Nat.pair n k)
    simp only [W, f, Nat.unpair_pair, decide_eq_true_eq, encode_injective.eq_iff, trial]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨_, _, hj⟩
    · rintro ⟨k, z, hz⟩
      exact ⟨Nat.pair k z, by simpa using hz⟩

def Avoid (A : Set ℕ) (Z : Oracle) (e : OracleCode) (G : Oracle) : Prop :=
  ∀ W : Oracle, OracleCode.eval (oracleFunction (join Z G)) e = oracleFunction W →
    projection W ≠ A

theorem avoid_dense {A : Set ℕ} {Z : Oracle} (ha : degree Z ∉ spectrum A) (e : OracleCode) :
    DenseReq (Avoid A Z e) := by
  intro s
  by_cases h : possible Z e s ⊆ A
  · refine ⟨s, List.prefix_rfl, ?_⟩
    intro G hG W he hw
    apply ha
    have eq : possible Z e s = A := by
      apply Set.Subset.antisymm h
      rw [← hw]
      rintro n ⟨k, hk⟩
      refine ⟨k, run_finite_extension hG _ _ ?_⟩
      rw [he]
      simp [oracleFunction, hk]
    rw [← eq]
    exact possible_ce Z e s
  · obtain ⟨n, ⟨k, t, ht, hout⟩, hn⟩ := Set.not_subset.mp h
    refine ⟨t, ht, ?_⟩
    intro G hG W he hw
    have hm := run_total hG _ _ hout
    rw [he] at hm
    apply hn
    rw [← hw]
    exact ⟨k, by simpa [oracleFunction] using hm⟩

theorem avoid_of_all {A : Set ℕ} {Z G : Oracle} (h : ∀ e, Avoid A Z e G) :
    degree (join Z G) ∉ spectrum A := by
  rintro ⟨W, hw, he⟩
  obtain ⟨e, hp⟩ := (OracleCode.turingReducible_iff_exists_code _ _).mp hw
  exact h e W hp he

theorem avoid {A : Set ℕ} {Z : Oracle} (ha : degree Z ∉ spectrum A) :
    Typical (fun G => degree (join Z G) ∉ spectrum A) :=
  ⟨OracleCode, inferInstance, Avoid A Z, avoid_dense ha, fun _ => avoid_of_all⟩

theorem fresh {A : Set ℕ} {Z : Oracle} (ha : degree Z ∉ spectrum A) :
    ∃ G, ¬ degree G ≤ degree Z ∧ degree (join Z G) ∉ spectrum A :=
  ((diagonal Z).and (avoid ha)).exists_oracle

end ContinuousDegrees.Forcing
