module

public import OAI.Computability.DegreeRigidity.Computability.Joins
public import OAI.Computability.DegreeRigidity.Effective.UniformOracle

/-!
# Turing oracles and enumeration spectra

A set is c.e. in an oracle if it is the projection of a relation computable
in that oracle. An enumeration spectrum consists of all Turing degrees
relative to which the set is c.e.
-/

@[expose] public section
namespace ContinuousDegrees

open OAI.TuringRigidity Encodable UniformOracle

/-- A total natural-number function computed by the binary oracle Z. -/
abbrev Computes (Z : Oracle) (f : ℕ → ℕ) :=
  Nat.RecursiveIn {oracleFunction Z} (fun n => Part.some (f n))

def val (Z : Oracle) (n : ℕ) : ℕ := if Z n then 1 else 0

theorem reads {X Z : Oracle} (h : degree X ≤ degree Z) : Computes Z (val X) :=
  RecursiveIn.iff_nat.mp h

theorem of_reads {X Z : Oracle} (h : Computes Z (val X)) : degree X ≤ degree Z :=
  RecursiveIn.iff_nat.mpr h

/-- Search the nth row for a marked entry, where all marked entries
in that row carry the same bit of X. -/
theorem read_rows {Z X : Oracle} {mark data : ℕ → ℕ}
    (hm : Computes Z mark) (hd : Computes Z data)
    (hex : ∀ n, ∃ k, mark (Nat.pair n k) = 1)
    (hs : ∀ n k, mark (Nat.pair n k) = 1 → data (Nat.pair n k) = val X n) :
    degree X ≤ degree Z := by
  let E (n k : ℕ) : Option ℕ :=
    if mark (Nat.pair n k) = 1 then some (data (Nat.pair n k)) else none
  have he : Computes Z (fun i => encode (E (Nat.unpair i).1 (Nat.unpair i).2)) := by
    have pf : Primrec (fun i : ℕ =>
        encode (if (Nat.unpair i).1 = 1 then some (Nat.unpair i).2 else none)) :=
      Primrec.encode.comp (Primrec.ite
        (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 1))
        (Primrec.option_some.comp (Primrec.snd.comp Primrec.unpair)) (Primrec.const none))
    exact (total_comp (total_primrec pf) (total_pair hm hd)).of_eq (fun i => by simp [E])
  apply of_reads
  apply total_search he
  · intro n k a ha
    by_cases h : mark (Nat.pair n k) = 1
    · symm
      simpa [E, h, hs n k h] using ha
    · simp [E, h] at ha
  · intro n
    obtain ⟨k, hk⟩ := hex n
    exact ⟨k, data (Nat.pair n k), by simp [E, hk]⟩

/-- The first-coordinate projection of a binary relation. -/
def projection (W : Oracle) : Set ℕ := {n | ∃ k, W (Nat.pair n k) = true}

/-- A is c.e. relative to t iff A is the projection of a t-computable relation. -/
def spectrum (A : Set ℕ) : Set Degree :=
  {t | ∃ W : Oracle, degree W ≤ t ∧ projection W = A}

theorem spectrum_up {A : Set ℕ} {s t : Degree} (h : s ∈ spectrum A) (le : s ≤ t) :
    t ∈ spectrum A := by
  obtain ⟨W, hw, rfl⟩ := h
  exact ⟨W, hw.trans le, rfl⟩

theorem countable_enumerated (s : Degree) :
    {A : Set ℕ | s ∈ spectrum A}.Countable := by
  obtain ⟨S, rfl⟩ := degree_surjective s
  exact (countable_reduces S).image projection

end ContinuousDegrees
