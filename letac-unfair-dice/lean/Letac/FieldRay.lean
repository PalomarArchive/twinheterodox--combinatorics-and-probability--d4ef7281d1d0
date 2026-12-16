module

public import Letac.FieldMarker

@[expose] public section
noncomputable section
namespace Letac
open Finset

namespace Fields

variable {E : Type} [Field E] [Algebra E ℝ]
variable {b : ℤ → ℝ} {t u : ℤ} {a c w r : ℝ} {j : ℕ}

variable {A B : Die} {d : Bool}

/-- The forced positions on one side, indexed by the power they detect. -/
def pos (d : Bool) (B : Die) (t : ℤ) (j : ℕ) := place d B (j*t)

def places (d : Bool) (B : Die) (t : ℤ) (J : ℕ) := (Icc 1 J).image (pos d B t)

structure Ray (E : Type) [Field E] [Algebra E ℝ] (w : ℝ) (B : Die) (d : Bool)
    (t : ℤ) (r : ℝ) : Prop where
  ht : 0 < t
  hr : r ≠ 0
  first : ∀ {j : ℕ} (P : Probe E w j),
    (∀ k : ℤ, k < j*t → P.f (line d B k) = 0) ∧
    P.f (line d B (j*t)) = (-r)^j

theorem ray (R : Relation (line d B) t u a c) (T : Pivot E t u w a c r) :
    Ray E w B d t r := ⟨R.ht,T.nonzero,fun P => first_power R T P⟩

variable {J : ℕ} {e : Bool} {s : ℝ}

theorem Ray.size (R : Ray E w B d t r) (J : ℕ) : (places d B t J).card = J := by
  rw [places,card_image_of_injective,Nat.card_Icc]
  · omega
  · intro i j h
    have he : (i:ℤ)*t = j*t := by
      unfold pos place at h
      split at h <;> omega
    exact_mod_cast mul_right_cancel₀ R.ht.ne' he

theorem Ray.light (R : Ray E w B d t r) (h : uniform A B)
    (hJ : J < (minpoly E w).natDegree) : places d B t J ⊆ B.light := by
  intro i hi
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  obtain ⟨P⟩ := probe_exists (lt_of_le_of_lt (mem_Icc.mp hk).2 hJ)
  exact is_light h d _ P (mem_Icc.mp hk).1 (by rw [(R.first P).2];exact pow_ne_zero _ (neg_ne_zero.mpr R.hr))

theorem Ray.order (R : Ray E w B d t r) (S : Ray E w B e u s)
    {i k : ℕ} (hk : k < (minpoly E w).natDegree)
    (he : pos d B t i = pos e B u k) : k ≤ i := by
  by_contra! h
  obtain ⟨P⟩ := probe_exists hk
  have hl : (i:ℤ)*t < k*t := mul_lt_mul_of_pos_right (by exact_mod_cast h) R.ht
  have hz := (R.first P).1 _ hl
  change P.f (B.coeff (pos d B t i)) = 0 at hz
  rw [he] at hz
  exact pow_ne_zero k (neg_ne_zero.mpr S.hr) ((S.first P).2.symm.trans hz)

theorem Ray.match_index (R : Ray E w B d t r) (S : Ray E w B e u s)
    (hJ : J < (minpoly E w).natDegree) {i k : ℕ} (hi : i ≤ J) (hk : k ≤ J)
    (he : pos d B t i = pos e B u k) : i = k :=
  le_antisymm (S.order R (hi.trans_lt hJ) he.symm) (R.order S (hk.trans_lt hJ) he)

theorem across (x y : ℤ) (d : Bool) (B : Die)
    (h : place d B x = place (!d) B y) : x+y = width B.labels B.nonempty := by
  unfold place atEnd extreme at h
  unfold width
  cases d <;> simp at h <;> omega

theorem Ray.limit (R : Ray E w B d t r) (S : Ray E w B (!d) u s)
    (hJ : J < (minpoly E w).natDegree) :
    (places d B t J ∩ places (!d) B u J).card ≤ 1 := by
  have unique (v : ℤ) (hv : v ∈ places d B t J ∩ places (!d) B u J) :
      ∃ i : ℕ, v = pos d B t i ∧ i * (t+u) = width B.labels B.nonempty := by
    obtain ⟨hl,hr⟩ := mem_inter.mp hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
    obtain ⟨k,hk,he⟩ := mem_image.mp hr
    obtain rfl := R.match_index S hJ (mem_Icc.mp hi).2 (mem_Icc.mp hk).2 he.symm
    exact ⟨i,rfl,by rw [mul_add];exact across _ _ d B he.symm⟩
  rw [card_le_one]
  intro x hx y hy
  obtain ⟨i,rfl,hi⟩ := unique _ hx
  obtain ⟨k,rfl,hk⟩ := unique _ hy
  have e : i = k := by exact_mod_cast mul_right_cancel₀ (add_pos R.ht S.ht).ne' (hi.trans hk.symm)
  rw [e]

end Fields
end Letac
