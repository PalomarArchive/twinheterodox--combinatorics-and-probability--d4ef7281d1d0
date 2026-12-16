module

public import TilingBoxes.NodeMatrix

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Finset Matrix

private theorem transfer {n a : ℕ}
    {F S : Matrix (Fin n ⊕ Fin a) (Fin n ⊕ Fin a) (ℤ[X])}
    {L V : Matrix (Fin n) (Fin n) (ℤ[X])} {P : Matrix (Fin a) (Fin n) (ℤ[X])}
    {A : Matrix (Fin a) (Fin a) (ℤ[X])} {W Y : Matrix (Fin n) (Fin a) (ℤ[X])}
    {f : ℤ[X]} (hS : S.det = 1) (hL : L.det ≠ 0)
    (hs : F * S = fromBlocks L 0 P A)
    (σ : Equiv.Perm (Fin n ⊕ Fin a)) (hp : F.submatrix id σ = fromBlocks V W 0 1)
    (hY : V * Y = f • W) :
    ∃ B, A * B = f • (1 : Matrix (Fin a) (Fin a) (ℤ[X])) := by
  let U := fromBlocks (0 : Matrix (Fin n) (Fin n) (ℤ[X])) (-Y)
    (0 : Matrix (Fin a) (Fin n) (ℤ[X])) (f • (1 : Matrix (Fin a) (Fin a) (ℤ[X])))
  let D := S.adjugate * U.submatrix σ.symm id
  have hd : fromBlocks L 0 P A * D =
      fromBlocks (0 : Matrix (Fin n) (Fin n) (ℤ[X])) 0
        (0 : Matrix (Fin a) (Fin n) (ℤ[X])) (f • (1 : Matrix (Fin a) (Fin a) (ℤ[X]))) := by
    rw [← hs,show D = S.adjugate * U.submatrix σ.symm id from rfl,
      ← Matrix.mul_assoc,Matrix.mul_assoc F S,mul_adjugate,hS,one_smul,mul_one]
    have h : F * U.submatrix σ.symm id = F.submatrix id σ * U := by
      simpa using (submatrix_mul_equiv F (U.submatrix σ.symm id) id σ id).symm
    rw [h,hp]
    unfold U
    rw [fromBlocks_multiply]
    simp [Matrix.mul_neg,hY,Matrix.mul_smul]
  rw [← fromBlocks_toBlocks D,fromBlocks_multiply,fromBlocks_inj] at hd
  have ht : D.toBlocks₁₂ = 0 := by
    apply poly_left_cancel hL
    simpa using hd.2.1
  refine ⟨D.toBlocks₂₂,?_⟩
  simpa [ht] using hd.2.2.2

/-- An integral polynomial right inverse after multiplying by a monomial and
one copy of each possible nontrivial cyclotomic. -/
theorem carlitz_clearing (a b c : ℕ) :
    ∃ B : Matrix (Fin a) (Fin a) (ℤ[X]),
      carlitz a b c * B = clearing a b c • (1 : Matrix (Fin a) (Fin a) (ℤ[X])) := by
  obtain ⟨S,hS,hs⟩ := frame_reduce a b c
  obtain ⟨Y,hY⟩ := gap_solver a b c
  have he : coords (ev (c+b)) 0 (c+b) = outsideV 0 b c := by
    ext i j : 1
    simp [coords,outsideV,outsideExp]
  have hL : (coords (ev (c+b)) 0 (c+b)).det ≠ 0 := by
    rw [he,outside_det]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by simp))
      (prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (by simp))) (gap_base_ne b c)
  exact transfer hS hL hs (orderCols a b c) (frame_reorder a b c) hY

end TilingBoxes
