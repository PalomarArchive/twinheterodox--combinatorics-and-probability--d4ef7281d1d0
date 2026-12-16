module

public import TilingBoxes.IntegerMinors
public import TilingBoxes.Lcm
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Finset Matrix

theorem active_range {a b c d : ℕ} (hd : 0 < d) (h : 0 < level a b c d) :
    1 < d ∧ d ≤ a+b+c-1 := by
  have := Nat.mod_lt a hd
  have := Nat.mod_le a d
  have := Nat.mod_le b d
  have := Nat.mod_le c d
  simp only [level,lt_min_iff] at h
  omega

theorem last_dvd_lcm (a b c : ℕ) :
    eval 1 (smithProduct a b c a) ∣ (L (a+b+c-1) : ℤ) := by
  let m := L (a+b+c-1)
  have hm : 0 < m := Lpos _
  have hs : smithProduct a b c a ∣ ∏ d ∈ m.divisors.erase 1, cyclotomic d ℤ := by
    apply prod_dvd_prod_of_subset
    intro d hd
    obtain ⟨hd,he⟩ := mem_filter.mp hd
    obtain ⟨hl,hu⟩ := active_range (mem_Icc.mp hd).1 (show 0 < level a b c d by omega)
    exact mem_erase.mpr ⟨hl.ne', Nat.mem_divisors.mpr
      ⟨Finset.dvd_lcm (f := id) (b := d) (mem_Icc.mpr ⟨hl.le,hu⟩),hm.ne'⟩⟩
  rw [prod_cyclotomic_eq_geom_sum hm] at hs
  have hh := _root_.map_dvd (evalRingHom (1:ℤ)) hs
  simpa [map_sum,m] using hh

theorem nonzero_minor {a k : ℕ} (b c : ℕ) (hk : k ≤ a) :
    eval 1 (minorProduct a b c k) ≠ 0 := by
  rw [← prefix_product b c hk,eval_prod]
  apply prod_ne_zero_iff.mpr
  intro j hj
  have h := _root_.map_dvd (evalRingHom (1:ℤ)) (smith_chain a b c ((mem_Icc.mp hj).2.trans hk))
  exact ne_zero_of_dvd_ne_zero (Int.ofNat_ne_zero.mpr (Lpos (a+b+c-1)).ne')
    (dvd_trans h (last_dvd_lcm a b c))

theorem volume_split (n b c : ℕ) :
    volume (n+1) b c = minorProduct (n+1) b c n * smithProduct (n+1) b c (n+1) := by
  rw [← smith_volume,← prefix_product b c (by omega : n ≤ n+1)]
  have h : (Icc 1 (n+1)).erase (n+1) = Icc 1 n := by
    ext j
    simp only [mem_erase,mem_Icc]
    omega
  rw [← h,prod_erase_mul _ _ (mem_Icc.mpr (by omega))]

theorem ordinary_inverse (n b c : ℕ) :
    ∃ B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ,
      ordinary (n+1) b c * B = eval 1 (smithProduct (n+1) b c (n+1)) • (1 : Matrix _ _ ℤ) := by
  let A := ordinary (n+1) b c
  let d := eval 1 (minorProduct (n+1) b c n)
  let s := eval 1 (smithProduct (n+1) b c (n+1))
  obtain ⟨u,hu⟩ := ordinary_det (n+1) b c
  have h : ∀ i j, d ∣ (u:ℤ) * A.adjugate i j := by
    intro i j
    rw [adjugate_fin_succ_eq_det_submatrix]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (integer_minors b c j.succAboveEmb i.succAboveEmb) _) _
  choose g hg using h
  let B := Matrix.of g
  have hB : d • B = (u:ℤ) • A.adjugate := by
    ext i j : 1
    exact (hg i j).symm
  have he : d • (A * B) = d • (s • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)) := by
    rw [← Matrix.mul_smul, hB, Matrix.mul_smul, mul_adjugate,smul_smul,smul_smul,
      mul_comm (u:ℤ) A.det]
    change A.det * (u:ℤ) = _ at hu
    rw [hu,volume_split,eval_mul]
  refine ⟨B, ?_⟩
  ext i j : 1
  have hd : d ≠ 0 := nonzero_minor b c (by omega)
  exact mul_left_cancel₀ hd (congrArg (fun M ↦ M i j) he)

theorem ordinary_mem (a b c : ℕ) (v : Fin a → ℤ) :
    ordinary a b c *ᵥ v ∈ relations a b c := by
  have hm : ordinary a b c *ᵥ v = ∑ j, v j • column a b c j := by
    ext i
    simp [mulVec,dotProduct,ordinary,Finset.sum_apply,mul_comm]
  rw [hm]
  exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

theorem exponent_bound {a : ℕ} (ha : 0 < a) (b c : ℕ) :
    (∀ x : Presented a b c, eval 1 (smithProduct a b c a) • x = 0) ∧
      eval 1 (smithProduct a b c a) ∣ (L (a+b+c-1):ℤ) := by
  refine ⟨?_,last_dvd_lcm a b c⟩
  obtain _|n := a
  · omega
  obtain ⟨B,hB⟩ := ordinary_inverse n b c
  intro x
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective (relations (n+1) b c) x
  rw [← Submodule.Quotient.mk_smul,Submodule.Quotient.mk_eq_zero]
  have hv := ordinary_mem (n+1) b c (B *ᵥ v)
  rw [Matrix.mulVec_mulVec,hB,Matrix.smul_mulVec,Matrix.one_mulVec] at hv
  exact hv

end TilingBoxes
