module

public import TilingBoxes.MonicBlock

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Finset Matrix

def tailCoeff (N a : ℕ) : Matrix (Fin a) (Fin a) (ℤ[X]) :=
  Matrix.of fun i j ↦ (rootBlock N * X^j.val).coeff (N+i.val)

def headCoeff (N a : ℕ) : Matrix (Fin N) (Fin a) (ℤ[X]) :=
  Matrix.of fun i j ↦ (rootBlock N * X^j.val).coeff i.val

theorem tail_det (N a : ℕ) : (tailCoeff N a).det = 1 := by
  have hu : (tailCoeff N a).IsUpperTriangular := by
    intro i j h
    change j < i at h
    rw [tailCoeff,of_apply,coeff_mul_X_pow',ite_eq_left (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by rw [rootBlock_degree];omega)
  have he (i : Fin a) : tailCoeff N a i i = 1 := by
    rw [tailCoeff,of_apply,coeff_mul_X_pow,rootBlock_top]
  rw [det_of_isUpperTriangular hu]
  simp [he]

def coords {m : ℕ} (f : Fin m → ℕ → ℤ[X]) (k n : ℕ) : Matrix (Fin m) (Fin n) (ℤ[X]) :=
  Matrix.of fun i j ↦ f i (k+j.val)

theorem coeff_blocks {m : ℕ} (f : Fin m → ℕ → ℤ[X]) (N a : ℕ) (i : Fin m) (j : Fin a) :
    (coords f 0 N * headCoeff N a + coords f N a * tailCoeff N a) i j =
    ∑ k ∈ range (N+a), f i k * (rootBlock N * X^j.val).coeff k := by
  rw [sum_range_add, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range,
      Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply]
  simp only [coords,headCoeff,tailCoeff,of_apply,zero_add]

def ev (N : ℕ) (i : Fin N) (k : ℕ) : ℤ[X] := (-(X:ℤ[X])^i.val)^k

def extract (a c : ℕ) (i : Fin a) (k : ℕ) : ℤ[X] := if k = c+i.val then 1 else 0

def frame (a b c : ℕ) : Matrix (Fin (c+b) ⊕ Fin a) (Fin (c+b) ⊕ Fin a) (ℤ[X]) :=
  fromBlocks (coords (ev (c+b)) 0 (c+b)) (coords (ev (c+b)) (c+b) a)
    (coords (extract a c) 0 (c+b)) (coords (extract a c) (c+b) a)

theorem frame_reduce (a b c : ℕ) :
    ∃ S : Matrix (Fin (c+b) ⊕ Fin a) (Fin (c+b) ⊕ Fin a) (ℤ[X]),
      S.det = 1 ∧ frame a b c * S = fromBlocks (coords (ev (c+b)) 0 (c+b))
        0 (coords (extract a c) 0 (c+b)) (carlitz a b c) := by
  let N := c+b
  have htop : coords (ev N) 0 N * headCoeff N a + coords (ev N) N a * tailCoeff N a = 0 := by
    ext i j : 1
    rw [coeff_blocks]
    exact rootBlock_sum N a i j
  have hbot : coords (extract a c) 0 N * headCoeff N a +
      coords (extract a c) N a * tailCoeff N a = carlitz a b c := by
    ext i j : 1
    rw [coeff_blocks]
    simp only [extract,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_range,
      ite_eq_left (show c+i.val < N+a by unfold N;omega)]
    exact carlitz_coeff a b c i j
  let S := fromBlocks (1 : Matrix (Fin N) (Fin N) (ℤ[X])) (headCoeff N a)
    (0 : Matrix (Fin a) (Fin N) (ℤ[X])) (tailCoeff N a)
  have hS : S.det = 1 := by unfold S; rw [det_fromBlocks_zero₂₁,det_one,tail_det,one_mul]
  refine ⟨S,hS,?_⟩
  unfold frame S
  unfold N at *
  rw [fromBlocks_multiply,htop,hbot,mul_one,Matrix.mul_zero,add_zero,Matrix.mul_one,
    Matrix.mul_zero,add_zero]

theorem frame_det (a b c : ℕ) :
    (frame a b c).det = (coords (ev (c+b)) 0 (c+b)).det * (carlitz a b c).det := by
  obtain ⟨S,hS,hs⟩ := frame_reduce a b c
  rw [← det_fromBlocks_zero₁₂ _ (coords (extract a c) 0 (c+b)) _,← hs,det_mul,hS,mul_one]

end TilingBoxes
