module

public import Letac.FieldRay
public import Mathlib.Data.Rat.Cast.Lemmas

@[expose] public section
noncomputable section
namespace Letac
open Finset

namespace Fields

variable {E : Type} [Field E] [Algebra E ℝ]
variable {b : ℤ → ℝ} {t u : ℤ} {a c w r : ℝ} {j : ℕ}

variable {A B : Die} {d : Bool}

theorem exceptional (R : Relation b t u a c) (hu : u < t) (hc : fixed E c)
    (irr : ∀ q : ℚ, c ≠ (q:ℝ)) (P : Probe E a j) (q : ℚ) :
    P.f (b (j*t+u)) ≠ (q:ℝ) := by
  obtain ⟨z,hz⟩ := marker R hu hc P u le_rfl
  rw [ite_eq_left rfl] at hz
  intro he
  apply irr ((z-q)/((-1:ℚ)^j * (j+1)))
  push_cast
  apply (eq_div_iff (by exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity) : (-1:ℝ)^j * (j+1) ≠ 0)).mpr
  linarith only [he,hz]

theorem mark_light (h : uniform A B) (R : Relation (line d B) t u a c)
    (hu : u < t) (hc : fixed E c) (irr : ∀ q : ℚ, c ≠ (q:ℝ)) (P : Probe E a j) :
    place d B (j*t+u) ∈ B.light := by
  have he := exceptional R hu hc irr P
  have hz : P.f (line d B (j*t+u)) ≠ 0 := by simpa using he 0
  by_cases hj : 0 < j
  · exact is_light h _ _ P hj hz
  have hone : P.f (line d B (j*t+u)) ≠ 1 := by simpa using he 1
  have h1 : P.f 1 = 1 := by
    obtain rfl : j=0 := by omega
    simpa using P.top
  by_contra hn
  unfold line at hz hone
  rw [h.swap.coeff _ hn] at hz hone
  rcases B.indicator_cases (place d B (j*t+u)) with h'|h'
  · exact hz (by rw [h',map_zero])
  · exact hone (by rw [h',h1])

theorem flip_pos (d : Bool) (B : Die) (k : ℤ) :
    place d B k = place (!d) B (width B.labels B.nonempty-k) := by
  cases d <;> simp [place,atEnd,extreme,width] <;> omega

theorem gap (R : Relation (line d B) t u a c) (hu : u < t) (hc : fixed E c)
    (irr : ∀ q : ℚ, c ≠ (q:ℝ)) (P : Probe E a j)
    {v : ℤ} (S : Ray E a B (!d) v 1) :
    (j:ℤ)*t + u + j*v < width B.labels B.nonempty := by
  have he := exceptional R hu hc irr P
  have eq (q : ℚ) : P.f (line (!d) B (width B.labels B.nonempty-(j*t+u))) ≠ (q:ℝ) := by
    simpa only [line,flip_pos d B] using he q
  obtain ⟨low,top⟩ := S.first P
  by_contra! h
  rcases lt_or_eq_of_le (show width B.labels B.nonempty-(j*t+u) ≤ j*v by omega) with hl|hl
  · apply eq 0
    rw [Rat.cast_zero,low _ hl]
  · apply eq ((-1:ℚ)^j)
    rw [hl,top]
    push_cast
    rfl

theorem same_side (d : Bool) (B : Die) (i k : ℤ) (he : place d B i = place d B k) :
    i = k := by
  unfold place at he
  split at he <;> omega

end Fields
end Letac
