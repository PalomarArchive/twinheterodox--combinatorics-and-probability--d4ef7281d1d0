module

public import LetacRolls.First

@[expose] public section
noncomputable section
namespace Letac.Rolls
open Finset
open scoped Classical

variable {A B : Die} {a : ℝ}

theorem affine_zero {z : ℝ} (ha : affine a z) (f : Probe) (h₁ : f 1 = 0)
    (h₂ : f a = 0) : f z = 0 := by
  obtain ⟨u,v,rfl⟩ := ha
  rw [show (u:ℝ) = u • (1:ℝ) by simp [Rat.smul_def],← Rat.smul_def]
  rw [map_add,map_smul,map_smul,h₁,h₂,smul_zero,smul_zero,add_zero]

namespace Small
variable (s : Small A B a)
include s

theorem new_by_second : ∃ j ∈ B.light, B.weight j ≠ 1-a ∧ j ≤ s.second := by
  by_contra! hn
  have ha : affine a (a*(1-a)) := by
    apply dual
    intro f hf hg
    let k := base A + s.second
    have hp := s.at_second
    have hsum := congrArg f (s.eq.normalized (show (pairs A B k).Nonempty from ⟨_,hp⟩))
    rw [map_sum,hf,sum_eq_single_of_mem _ hp] at hsum
    · simpa only [s.value _ s.lightA,s.complementary] using hsum
    rintro ⟨i,j⟩ ht he
    obtain ⟨hi,hj,eq⟩ := mem_pairs.mp ht
    have le : base A ≤ i := A.labels.min'_le _ hi
    change i+j=base A+s.second at eq
    by_cases hl : j ∈ B.light
    · have hu : i ∉ A.light := fun h ↦ he (s.only_first le_rfl ht h hl)
      have hw : B.weight j = 1-a := by by_contra h;have := hn j hl h;omega
      rw [s.eq.unit hi hu,hw,one_mul,map_sub,hf,hg,sub_zero]
    rw [s.eq.swap.unit hj hl,mul_one]
    by_cases hl' : i ∈ A.light
    · rw [s.value _ hl',hg]
    rw [s.eq.unit hi hl',hf]
  obtain ⟨u,v,hu⟩ := ha
  have ne := s.indep u (v-1) 1 (by push_cast;linarith)
  exact one_ne_zero ne.2.2

theorem not_affine (hall : ∀ j ∈ B.labels, affine a (B.weight j)) : False := by
  obtain ⟨i,hi⟩ := s.ha
  have hc : Nonempty (Chart A a) := by
    let u (x) := if x ∈ A.light then (0:ℚ) else 1
    let v (x) := if x ∈ A.light then (1:ℚ) else 0
    refine ⟨⟨u,v,?_,s.indep,⟨_,(mem_filter.mp hi).1,s.value i hi⟩⟩⟩
    intro j hj
    by_cases hh : j ∈ A.light
    · simp [u,v,hh,s.value _ hh]
    simp [u,v,hh,s.eq.unit hj hh]
  obtain ⟨c⟩ := hc
  have ha : affine a (a^2) := by
    apply dual
    intro f hf hg
    apply c.zero_power s.eq
    simp only [project,mask,Encoding.encode]
    exact sum_eq_zero fun j hj ↦ by rw [affine_zero (hall j hj) f hf hg,map_zero]
  obtain ⟨u,v,hu⟩ := ha
  have ne := s.indep u v (-1) (by push_cast;linarith)
  norm_num at ne

end Small
end Letac.Rolls
