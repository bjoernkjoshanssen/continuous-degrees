module

public import ContinuousDegrees.Selman
public import ContinuousDegrees.Approximations

/-!
# One program for all enumerations

Membership in a finite valid condition can be certified by bounded
search in any relation projecting onto B. Combining the certificate
with a finite computation yields the uniform form of Selman's theorem.
-/

@[expose] public section
namespace ContinuousDegrees.Selman
open OAI.TuringRigidity
open CommonIdeal ContinuousDegrees.Cube Encodable

def Verified (W : Oracle) (t : List Bool) (m : ℕ) : Prop :=
  ∀ v < t.length, t.getD v false = true → ∃ j < m, W (Nat.pair (l v) j) = true

theorem valid_iff {W : Oracle} {B : Set ℕ} (hw : projection W = B) (t : List Bool) :
    Valid B t ↔ ∃ m, Verified W t m := by
  rw [← hw]
  constructor
  · intro ht
    suffices h : ∀ k ≤ t.length, ∃ m, ∀ v < k, t.getD v false = true →
        ∃ j < m, W (Nat.pair (l v) j) = true from h _ le_rfl
    intro k
    induction k with
    | zero => exact fun _ => ⟨0, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨m, hm⟩ := ih (by omega)
      have last : ∃ u, t.getD k false = true → W (Nat.pair (l k) u) = true := by
        by_cases h : t.getD k false = true
        · obtain ⟨u, hu⟩ := ht k hk h
          exact ⟨u, fun _ => hu⟩
        · exact ⟨0, fun he => False.elim (h he)⟩
      obtain ⟨u, hu⟩ := last
      refine ⟨m+u+1, ?_⟩
      intro v hv he
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hv) with h | rfl
      · obtain ⟨j, hj, ha⟩ := hm v h he
        exact ⟨j, by omega, ha⟩
      · exact ⟨u, by omega, hu he⟩
  · rintro ⟨m, hm⟩ v hv he
    obtain ⟨j, _, hj⟩ := hm v hv he
    exact ⟨j, hj⟩

variable {ι : Type}

theorem check_uniform (W : ι → Oracle) {T : ℕ → List Bool} {M : ℕ → ℕ}
    (ht : Primrec T) (hm : Primrec M) :
    Uniform (fun i => val (W i)) (fun i b => flag (Verified (W i) (T b) (M b))) := by
  let Q i := val (W i)
  let u := Uniform.input Q
  have seen := ((Uniform.query Q).comp (u.left.right.left.pair u.right)).any (u.left.map hm)
  have active : Primrec (fun z => if (T (l z)).getD (r z) false then (1:ℕ) else 0) :=
    Primrec.ite (Primrec.eq.comp ((Primrec.list_getD false).comp
      (ht.comp (Primrec.fst.comp Primrec.unpair)) (Primrec.snd.comp Primrec.unpair))
      (Primrec.const true)) (Primrec.const 1) (Primrec.const 0)
  have bad := (seen.sel (.num Q 0) (Uniform.prim Q active)).any
    (Uniform.prim Q (Primrec.list_length.comp ht))
  have hb : Uniform Q (fun i b => flag (¬ Verified (W i) (T b) (M b))) := by
    apply bad.congr
    intro i b
    apply congrArg flag
    apply propext
    simp only [l_pair, r_pair, flag_one, Q, val, Verified]
    push Not
    apply exists_congr
    intro v
    by_cases h : ∃ j < M b, W i (Nat.pair (l v) j) = true
    · obtain ⟨j, hj, hw⟩ := h
      have hn : ¬ ∀ j < M b, W i (Nat.pair (l v) j) = false :=
        fun he => by simpa [hw] using he j hj
      have he : ∃ j < M b, W i (Nat.pair (l v) j) = true := ⟨j, hj, hw⟩
      simp [he, hn]
    · have hn : ∀ j < M b, W i (Nat.pair (l v) j) = false := by simpa using h
      simp [h]
      exact fun _ _ => hn
  apply (hb.sel (.num Q 0) (.num Q 1)).congr
  intro i b
  by_cases h : Verified (W i) (T b) (M b) <;> simp [flag, h]

/-- The suffix used by a finite, time-bounded trial. -/
def stem (s : List Bool) (z : ℕ) := s ++ BorelGeneric.word (l (r z))

theorem stem_prim (s : List Bool) : Primrec (stem s) :=
  Primrec.list_append.comp (Primrec.const s) (Primrec.option_getD_default.comp
    (Primrec.decode.comp (Primrec.fst.comp
      (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))))

theorem trials (B : Set ℕ) (e : OracleCode) (s : List Bool) :
    ∃ d : Nat.Partrec.Code, ∀ n, n ∈ outputs B e s ↔
      ∃ k z, Valid B (stem s z) ∧ searchTrial empty d (Nat.pair n k) z = some 1 := by
  obtain ⟨d, hd⟩ := finiteRun_code e s
  refine ⟨d, ?_⟩
  intro n
  constructor
  · rintro ⟨k, _, ⟨w, rfl⟩, hv, hr⟩
    obtain ⟨c, hc⟩ := BorelGeneric.word_surjective w
    rw [← hc] at hv hr
    obtain ⟨m, hm⟩ := (finiteRun_approximates empty e s c (Nat.pair n k)).2 1 hr
    have hfin := hm m le_rfl
    dsimp only at hfin
    rw [← hd] at hfin
    obtain ⟨j, hj⟩ := Nat.Partrec.Code.evaln_complete.mp hfin
    exact ⟨k, Nat.pair m (Nat.pair c j), by simpa [stem] using hv,
      by simpa [searchTrial] using hj⟩
  · rintro ⟨k, z, hv, hz⟩
    have hfin := Nat.Partrec.Code.evaln_sound
      (show 1 ∈ searchTrial empty d (Nat.pair n k) z from hz)
    rw [hd] at hfin
    exact ⟨k, stem s z, List.prefix_append _ _, hv, (finiteRun_approximates empty e s
      (l (r z)) (Nat.pair n k)).1 (l z) 1 hfin⟩

theorem uniformize {A B : Set ℕ} (h : spectrum B ⊆ spectrum A)
    {W : ι → Oracle} (hw : ∀ i, projection (W i) = B) :
    ∃ V : ι → Oracle, Uniform (fun i => val (W i)) (fun i => val (V i)) ∧
      ∀ i, projection (V i) = A := by
  obtain ⟨e, s, rfl⟩ := fixed_program h
  obtain ⟨d, hd⟩ := trials B e s
  let Q i := val (W i)
  let u := Uniform.input Q
  have pr : Primrec r := Primrec.snd.comp Primrec.unpair
  have pl : Primrec l := Primrec.fst.comp Primrec.unpair
  have cert := check_uniform W ((stem_prim s).comp (pl.comp (pr.comp pr))) (pr.comp (pr.comp pr))
  have prog : Uniform Q (fun _ b => encode (searchTrial empty d (l b) (r b))) :=
    Uniform.closed Q (searchTrial_recursive empty d)
  have eq : Primrec (fun v : ℕ => if v = encode (some 1 : Option ℕ) then 1 else 0) :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const _))
      (Primrec.const 1) (Primrec.const 0)
  have runTrial := (prog.comp ((u.left.pair u.right.left).pair u.right.right.left)).map eq
  have test := cert.sel runTrial (.num Q 0)
  apply test.project
  intro i n
  rw [hd]
  simp only [l_pair, r_pair, flag_one, encode_injective.eq_iff]
  constructor
  · rintro ⟨k, z, hv, hz⟩
    obtain ⟨m, hm⟩ := (valid_iff (hw i) _).mp hv
    exact ⟨Nat.pair k (Nat.pair z m), by simp [hm, hz]⟩
  · rintro ⟨b, hb⟩
    split at hb
    next hv =>
      exact ⟨l b, l (r b), (valid_iff (hw i) _).mpr ⟨r (r b), by simpa using hv⟩,
        by simpa using hb⟩
    next => contradiction

end ContinuousDegrees.Selman
