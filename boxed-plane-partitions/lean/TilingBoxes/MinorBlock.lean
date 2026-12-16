module

public import TilingBoxes.Clearing

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Finset Matrix

private theorem minor_block {k l : ℕ}
    {A B : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) (ℤ[X])} {f : ℤ[X]}
    (h : A * B = f • (1 : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) (ℤ[X]))) :
    A.det ∣ A.toBlocks₁₁.det * f^l := by
  have h' := h
  rw [← fromBlocks_toBlocks A,← fromBlocks_toBlocks B,fromBlocks_multiply,
    ← fromBlocks_one,fromBlocks_smul,fromBlocks_inj] at h'
  let U := fromBlocks (1 : Matrix (Fin k) (Fin k) (ℤ[X])) B.toBlocks₁₂
    (0 : Matrix (Fin l) (Fin k) (ℤ[X])) B.toBlocks₂₂
  have he : A * U = fromBlocks A.toBlocks₁₁ 0 A.toBlocks₂₁
      (f • (1 : Matrix (Fin l) (Fin l) (ℤ[X]))) := by
    unfold U
    conv_lhs => lhs; rw [← fromBlocks_toBlocks A]
    rw [fromBlocks_multiply,h'.2.1,h'.2.2.2]
    simp
  refine ⟨U.det,?_⟩
  rw [← det_mul,he,det_fromBlocks_zero₁₂,det_smul,det_one,mul_one,Fintype.card_fin]

private theorem extend_minor {k a : ℕ} (u : Fin k ↪ Fin a) :
    ∃ e : (Fin k ⊕ Fin (a-k)) ≃ Fin a, ∀ i, e (.inl i) = u i := by
  classical
  let e := Equiv.ofInjective u u.injective
  have he : Fintype.card (Fin (a-k)) = Fintype.card ((Set.range u)ᶜ : Set (Fin a)) := by
    rw [Fintype.card_compl_set,← Fintype.card_congr e,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  refine ⟨(Equiv.sumCongr e (Fintype.equivOfCardEq he)).trans (Equiv.Set.sumCompl _),?_⟩
  intro i
  rfl

theorem cleared_minors {a k : ℕ} (A B : Matrix (Fin a) (Fin a) (ℤ[X])) (f : ℤ[X])
    (h : A * B = f • (1 : Matrix (Fin a) (Fin a) (ℤ[X]))) (u v : Fin k ↪ Fin a) :
    A.det ∣ (A.submatrix u v).det * f^(a-k) := by
  obtain ⟨e,he⟩ := extend_minor u
  obtain ⟨e',he'⟩ := extend_minor v
  have h' : A.submatrix e e' * B.submatrix e' e =
      f • (1 : Matrix (Fin k ⊕ Fin (a-k)) (Fin k ⊕ Fin (a-k)) (ℤ[X])) := by
    rw [submatrix_mul_equiv,h]
    ext i j : 1
    simp [Matrix.one_apply]
  have heq : (A.submatrix e e').toBlocks₁₁ = A.submatrix u v := by
    ext i j : 1
    simp [toBlocks₁₁,he,he']
  rw [← heq]
  apply dvd_trans _ (minor_block h')
  change A.det ∣ (A.reindex e.symm e'.symm).det
  rw [det_reindex]
  exact dvd_mul_left _ _

end TilingBoxes
