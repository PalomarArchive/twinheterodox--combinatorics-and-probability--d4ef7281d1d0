module

public import TilingBoxes.Chain
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Finset
open scoped Pointwise

def carries (N k : ℕ) := (Icc 1 N).filter fun d ↦ ¬Good N k d

def commonFactors (N l u : ℕ) := (Icc 1 N).filter fun d ↦ ∀ k ∈ Icc l u, ¬Good N k d

def gaussian (N k : ℕ) : ℤ[X] := ∏ d ∈ carries N k, cyclotomic d ℤ

def commonProduct (N l u : ℕ) : ℤ[X] := ∏ d ∈ commonFactors N l u, cyclotomic d ℤ

def residueProduct (N l u k : ℕ) : ℤ[X] :=
  ∏ d ∈ carries N k \ commonFactors N l u, cyclotomic d ℤ

theorem gaussian_split {N k l u : ℕ} (hk : k ∈ Icc l u) :
    gaussian N k = commonProduct N l u * residueProduct N l u k := by
  have hs : commonFactors N l u ⊆ carries N k := by
    intro d hd
    obtain ⟨h,h'⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨h,h' k hk⟩
  exact ((prod_sdiff hs).symm.trans (mul_comm _ _))

theorem eval_cyclotomic_image {R : Type*} [CommRing R] (f : ℤ[X] →+* R) (d : ℕ) :
    (cyclotomic d R).eval (f X) = f (cyclotomic d ℤ) := by
  rw [cyclotomic.eval_apply,← map_cyclotomic d (C : ℤ →+* ℤ[X]),eval_map,eval₂_C_X]

theorem unit_residues (N : ℕ) {l u : ℕ} (hlu : l ≤ u) :
    Ideal.span (residueProduct N l u '' (↑(Icc l u) : Set ℕ)) = ⊤ := by
  classical
  by_contra h
  obtain ⟨M,hM,hsub⟩ := Ideal.exists_le_maximal _ h
  let f := Ideal.Quotient.mk M
  let S := (Icc 1 N).filter fun d ↦ f (cyclotomic d ℤ) = 0
  have hp : ∀ d ∈ S, 0 < d := fun _ hd ↦ (mem_Icc.mp (mem_filter.mp hd).1).1
  have hz (d : ℕ) (hd : d ∈ S) : (cyclotomic d (ℤ[X] ⧸ M)).IsRoot (f X) := by
    rw [IsRoot.def,eval_cyclotomic_image]
    exact (mem_filter.mp hd).2
  obtain ⟨k,hk,hgood⟩ := common_minimum N hlu S hp (fun d hd e he ↦
    root_chain _ (hp d hd) (hp e he) (hz d hd) (hz e he))
  have hzero : f (residueProduct N l u k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hsub (Ideal.subset_span ⟨k,hk,rfl⟩))
  rw [residueProduct,map_prod] at hzero
  obtain ⟨d,hd,he⟩ := prod_eq_zero_iff.mp hzero
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hd
  obtain ⟨hd',hbad⟩ := mem_filter.mp h₁
  apply h₂
  refine mem_filter.mpr ⟨hd',fun i hi hi' ↦ hbad ?_⟩
  exact hgood d (mem_filter.mpr ⟨hd',he⟩) ⟨i,hi,hi'⟩

theorem interval_ideal (N : ℕ) {l u : ℕ} (hlu : l ≤ u) :
    Ideal.span (gaussian N '' (↑(Icc l u) : Set ℕ)) =
      Ideal.span ({commonProduct N l u} : Set ℤ[X]) := by
  have he : gaussian N '' (↑(Icc l u) : Set ℕ) =
      ({commonProduct N l u} : Set ℤ[X]) * (residueProduct N l u '' (↑(Icc l u) : Set ℕ)) := by
    rw [Set.singleton_mul,Set.image_image]
    exact Set.image_congr fun k hk ↦ gaussian_split hk
  rw [he,← Ideal.span_mul_span,unit_residues N hlu,Ideal.mul_top]

end TilingBoxes
