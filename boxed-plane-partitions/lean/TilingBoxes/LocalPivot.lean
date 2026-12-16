module

public import TilingBoxes.FirstFactor
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace TilingBoxes
open Matrix
variable {R : Type*} [CommRing R]

theorem local_pivot [IsLocalRing R] (A : Matrix (Fin 2) (Fin 2) R) (g : R)
    (h : Ideal.span (Set.range (fun z : Fin 2 × Fin 2 ↦ A z.1 z.2)) =
      Ideal.span ({g} : Set R)) :
    ∃ D : Matrix (Fin 2) (Fin 2) R, A = g • D ∧ ∃ i j, IsUnit (D i j) := by
  have hd : ∀ i j, g ∣ A i j := by
    intro i j
    rw [← Ideal.mem_span_singleton,← h]
    exact Ideal.subset_span ⟨(i,j),rfl⟩
  choose d hd using hd
  have he : A = g • Matrix.of d := by ext i j : 1;exact hd i j
  by_cases hg : g = 0
  · exact ⟨1, by rw [he,hg,zero_smul,zero_smul],0,0, by simp⟩
  have hm : g ∈ Ideal.span (Set.range (fun z : Fin 2 × Fin 2 ↦ A z.1 z.2)) := by
    rw [h]
    exact Ideal.subset_span (Set.mem_singleton g)
  obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hm
  let w (z : Fin 2 × Fin 2) := v z * d z.1 z.2
  have hs : g * ∑ z, w z = g := by
    rw [Finset.mul_sum]
    refine Eq.trans ?_ hv
    exact Finset.sum_congr rfl fun z _ ↦ by rw [smul_eq_mul,hd];unfold w;ring
  have hu : IsUnit (∑ z, w z) := by
    by_contra hnu
    have h1 := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ hnu
    apply hg
    apply h1.mul_right_cancel
    rw [mul_sub,mul_one,hs,sub_self,zero_mul]
  obtain ⟨z,_,hz⟩ := IsLocalRing.exists_of_isUnit_sum hu
  exact ⟨Matrix.of d,he,z.1,z.2,isUnit_of_mul_isUnit_right hz⟩

end TilingBoxes
