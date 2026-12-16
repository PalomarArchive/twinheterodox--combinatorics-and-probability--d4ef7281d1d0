module

public import TilingBoxes.FrameOrder

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Finset Matrix

def outsideExp (a c i : ℕ) := if i < c then i else i+a

def outsideV (a b c : ℕ) : Matrix (Fin (c + b)) (Fin (c + b)) (ℤ[X]) :=
  Matrix.of fun i j ↦ ev (c + b) i (outsideExp a c j.val)

def orderCols (a b c : ℕ) : Equiv.Perm (Fin (c + b) ⊕ Fin a) :=
  finSumFinEquiv.symm.permCongr (framePerm a b c)

theorem frame_top (a b c : ℕ) (i : Fin (c + b)) (j : Fin (c + b) ⊕ Fin a) :
    frame a b c (.inl i) j = ev (c + b) i (finSumFinEquiv j).val := by
  cases j <;> simp [frame,coords]

theorem frame_bottom (a b c : ℕ) (i : Fin a) (j : Fin (c + b) ⊕ Fin a) :
    frame a b c (.inr i) j = extract a c i (finSumFinEquiv j).val := by
  cases j <;> simp [frame,coords]

theorem order_out (a b c : ℕ) (j : Fin (c + b)) :
    (finSumFinEquiv (orderCols a b c (.inl j))).val = outsideExp a c j.val := by
  simp [orderCols,framePerm_val,outsideExp]

theorem order_mid (a b c : ℕ) (j : Fin a) :
    (finSumFinEquiv (orderCols a b c (.inr j))).val = c+j.val := by
  simp only [orderCols,Equiv.permCongr_apply,Equiv.symm_symm,
    Equiv.apply_symm_apply,framePerm_val,finSumFinEquiv_apply_right,Fin.val_natAdd]
  split_ifs <;> omega

theorem frame_reorder (a b c : ℕ) :
    (frame a b c).submatrix id (orderCols a b c) =
      fromBlocks (outsideV a b c) (coords (ev (c + b)) c a) 0 1 := by
  ext i j : 1
  rcases i with i|i <;> rcases j with j|j
  · rw [submatrix_apply,id_eq,frame_top,order_out]
    rfl
  · rw [submatrix_apply,id_eq,frame_top,order_mid]
    rfl
  · rw [submatrix_apply,id_eq,frame_bottom,order_out,fromBlocks_apply₂₁,Matrix.zero_apply]
    unfold extract outsideExp
    split_ifs <;> first | rfl | omega
  · rw [submatrix_apply,id_eq,frame_bottom,order_mid,fromBlocks_apply₂₂,Matrix.one_apply]
    simp [extract,Fin.val_inj,eq_comm]

theorem frame_det_gap (a b c : ℕ) :
    (-1:ℤ[X])^(a*b) * (frame a b c).det = (outsideV a b c).det := by
  have h := congrArg Matrix.det (frame_reorder a b c)
  rw [det_permute',orderCols,Equiv.Perm.sign_permCongr,frame_sign,
    det_fromBlocks_zero₂₁,det_one,mul_one] at h
  simpa using h

def gapV (a b c : ℕ) :=
  vandermonde (fun j : Fin (c + b) ↦ (X:ℤ[X])^(outsideExp a c j.val))

def baseSign (N : ℕ) : ℤ[X] := ∏ j : Fin N, (-1:ℤ[X])^j.val

theorem outside_det (a b c : ℕ) :
    (outsideV a b c).det = ((-1:ℤ[X])^(a*b) * baseSign (c + b)) * (gapV a b c).det := by
  have he : outsideV a b c = Matrix.of (fun i j : Fin (c + b) ↦
      (-1:ℤ[X])^(outsideExp a c j.val) * (gapV a b c)ᵀ i j) := by
    ext i j : 1
    simp only [outsideV,ev,of_apply,transpose_apply,gapV,vandermonde_apply]
    rw [neg_pow,← pow_mul,← pow_mul,Nat.mul_comm i.val]
  rw [he,det_mul_row,det_transpose]
  have hs (j : Fin (c + b)) : (-1:ℤ[X])^outsideExp a c j.val =
      (if j.val < c then 1 else (-1:ℤ[X])^a) * (-1:ℤ[X])^j.val := by
    unfold outsideExp
    split <;> simp [pow_add,mul_comm]
  simp_rw [hs]
  rw [prod_mul_distrib,← baseSign,Fin.prod_univ_add]
  simp [pow_mul]

/-- The two Vandermonde determinants, before dividing by any polynomial. -/
theorem carlitz_vandermonde (a b c : ℕ) :
    (gapV 0 b c).det * (carlitz a b c).det = (gapV a b c).det := by
  have h := frame_det_gap a b c
  have he : coords (ev (c + b)) 0 (c + b) = outsideV 0 b c := by
    ext i j : 1
    simp [coords,outsideV,outsideExp]
  rw [frame_det,he,outside_det,outside_det,zero_mul,pow_zero,one_mul,
    ← mul_assoc,← mul_assoc] at h
  have hne : baseSign (c + b) ≠ 0 := prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (by simp)
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (a*b) (show (-1:ℤ[X]) ≠ 0 by simp)) hne)
  simpa only [mul_assoc] using h

end TilingBoxes
