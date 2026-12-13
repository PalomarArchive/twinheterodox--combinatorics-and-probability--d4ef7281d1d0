module

public import LetacValues.Partner

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {A B : Die} {x m : ℤ} {a c s v w z : ℝ}

/-- A small weight also belongs to a difference triple. No partner can
use the chosen label m, since their combined contribution would be too small. -/
theorem uniform.low_triple (h : uniform A B) (t : thin A B) (hx : x ∈ A.light)
    (hm : m ∈ B.labels) (hlt : A.weight x + B.weight m < 1) :
    ∃ k j, (x,j) ∈ diagonal A B k ∧ 3 ≤ (diagonal A B k).card := by
  apply missed hx hm
  intro j hj
  obtain ⟨u,v,ht,hn⟩ := h.competitor hx hj
  obtain ⟨hu,hv,he⟩ := mem_pairs.mp ht
  have hvj : v ≠ j := fun e ↦ hn (Prod.ext (by dsimp; omega) e)
  refine ⟨v,mem_erase.mpr ⟨?_,hv⟩,hvj,by rwa [show x+j-v=u by omega]⟩
  rintro rfl
  have p : (x,j) ∈ pairs A B (x+j) := mem_pairs.mpr ⟨(mem_filter.mp hx).1,hj,rfl⟩
  have eq : A.weight u * B.weight v + A.weight x * B.weight j = 1 := h.sum_pair t ht p hn
  linarith [mul_le_of_le_one_left (h.swap.weight_range hv).1.le (h.weight_range hu).2,
    mul_le_of_le_one_right (h.fraction hx).1.le (h.swap.weight_range hj).2]

structure Opposite (B : Die) (a c s v w : ℝ) : Prop where
  ms : s ∈ B.values
  mv : v ∈ B.values
  mw : w ∈ B.values
  e : v + a*s = 1
  f : w + c*s = 1
  g : a*w + c*v = 1

theorem Opposite.unique {s' v' w' : ℝ} (d : Opposite B a c s v w)
    (d' : Opposite B a c s' v' w') (ha : 0 < a) (hc : 0 < c) :
    s = s' ∧ v = v' ∧ w = w' := by
  have hs : s = s' := by
    apply mul_left_cancel₀ (show 2*a*c ≠ 0 from (by positivity))
    linear_combination c*(d.e-d'.e) + a*(d.f-d'.f) - (d.g-d'.g)
  subst s'
  exact ⟨rfl,by linarith only [d.e,d'.e],by linarith only [d.f,d'.f]⟩

end Letac
