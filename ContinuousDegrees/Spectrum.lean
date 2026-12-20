module

public import ContinuousDegrees.Thresholds

/-!
# Continuous degrees of points in the Hilbert cube

We use the characterization in Miller (2004), Corollary 4.3. A point x
is below y if every oracle computing a name for y computes a name for x.
Represent the quotient by the image of the map sending each point to its
spectrum of names. The order is reverse inclusion.
-/

@[expose] public section
namespace ContinuousDegrees
open OAI.TuringRigidity

/-- A continuous degree is the spectrum of a point in the Hilbert cube.
Almost totality is a theorem about these spectra. -/
@[ext] structure ContinuousDegree where
  upper : Set Degree
  point : ∃ x : Cube.Point, upper = Cube.names x

namespace ContinuousDegree

instance : PartialOrder ContinuousDegree where
  le x y := y.upper ⊆ x.upper
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h k := k.trans h
  le_antisymm _ _ h k := ContinuousDegree.ext (Set.Subset.antisymm k h)

/-- The degree of a sequence of reals in the unit interval. -/
def ofPoint (x : Cube.Point) : ContinuousDegree := ⟨Cube.names x, x, rfl⟩

theorem ofPoint_surjective : Function.Surjective ofPoint := by
  intro d
  obtain ⟨x, hx⟩ := d.point
  exact ⟨x, ContinuousDegree.ext hx.symm⟩

/-- The order on degrees, expressed directly using binary oracles. -/
theorem ofPoint_le_iff (x y : Cube.Point) :
    ofPoint x ≤ ofPoint y ↔
      ∀ Z : Oracle, degree Z ∈ Cube.names y → degree Z ∈ Cube.names x := by
  constructor
  · exact fun h _ hy => h hy
  · intro h s
    obtain ⟨Z, rfl⟩ := degree_surjective s
    exact h Z

theorem realized (d : ContinuousDegree) : ∃ A : Set ℕ, d.upper = spectrum A := by
  obtain ⟨x, hx⟩ := d.point
  exact ⟨Cube.cuts x, hx⟩

theorem almostTotal (d : ContinuousDegree) (t : Degree) (h : ¬ d.upper ⊆ Set.Ici t) :
    ∃ u : Degree, d.upper ∩ Set.Ici t = Set.Ici u := by
  obtain ⟨x, hx⟩ := d.point
  rw [hx] at h ⊢
  exact Cube.almost_total x t h

/-- Embed the ordinary Turing degrees by principal spectra. -/
def total (s : Degree) : ContinuousDegree where
  upper := Set.Ici s
  point := by
    obtain ⟨X, rfl⟩ := degree_surjective s
    exact ⟨Cube.vertex X, (Cube.vertex_names X).symm⟩

theorem upper_mono {x : ContinuousDegree} {s t : Degree}
    (h : s ∈ x.upper) (le : s ≤ t) : t ∈ x.upper := by
  obtain ⟨A, he⟩ := x.realized
  rw [he] at h ⊢
  exact spectrum_up h le

@[simp] theorem le_total {x : ContinuousDegree} {t : Degree} :
    x ≤ total t ↔ t ∈ x.upper :=
  ⟨fun h => h (show t ≤ t from le_rfl), fun h _ hu => upper_mono h hu⟩

@[simp] theorem total_le_total {s t : Degree} : total s ≤ total t ↔ s ≤ t :=
  le_total

@[simp] theorem total_lt_total {s t : Degree} : total s < total t ↔ s < t := by
  simp only [lt_iff_le_not_ge, total_le_total]

theorem total_injective : Function.Injective total :=
  fun _ _ h => le_antisymm (total_le_total.mp h.le) (total_le_total.mp h.ge)

instance : OrderBot ContinuousDegree where
  bot := total ⊥
  bot_le _ t _ := (bot_le : (⊥ : Degree) ≤ t)

def IsTotal (x : ContinuousDegree) : Prop := ∃ t, total t = x

end ContinuousDegree
end ContinuousDegrees
