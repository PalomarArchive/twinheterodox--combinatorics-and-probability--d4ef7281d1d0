module

public import TilingBoxes.BlockIdentity
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section
noncomputable section
namespace TilingBoxes
open Finset Matrix

/-- After the first c positions, move the last a positions before the b positions. -/
def frameIndex (a b c : ℕ) (i : Fin (c + b + a)) : Fin (c + b + a) :=
  ⟨if i.val < c then i.val else if i.val < c+b then i.val+a else i.val-b,by split_ifs <;> omega⟩

def framePerm (a b c : ℕ) : Equiv.Perm (Fin (c + b + a)) :=
  Equiv.ofBijective (frameIndex a b c) (Finite.injective_iff_bijective.mp (by
    intro i j h
    apply Fin.ext
    have he := congrArg Fin.val h
    simp only [frameIndex] at he
    split_ifs at he <;> omega))

theorem framePerm_val (a b c : ℕ) (i : Fin (c + b + a)) :
    (framePerm a b c i).val =
      if i.val < c then i.val else if i.val < c+b then i.val+a else i.val-b := rfl

private theorem frame_inversions (a b c : ℕ) (i : Fin (c + b + a)) :
    (∏ j ∈ Ioi i, (if framePerm a b c i < framePerm a b c j then 1 else -1 : ℤˣ)) =
      if c ≤ i.val ∧ i.val < c+b then (-1:ℤˣ)^a else 1 := by
  have he : Ioi i = univ.filter (fun j ↦ i < j) := by ext; simp
  rw [he,prod_filter]
  have h (j : Fin (c + b + a)) :
      (if i < j then (if framePerm a b c i < framePerm a b c j then 1 else -1 : ℤˣ) else 1) =
      if c ≤ i.val ∧ i.val < c+b ∧ c+b ≤ j.val then -1 else 1 := by
    simp only [Fin.lt_def,framePerm_val]
    split_ifs <;> first | rfl | omega
  simp_rw [h]
  rw [Fin.prod_univ_add]
  have h₁ (j : Fin (c+b)) : ¬(c+b ≤ (Fin.castAdd a j).val) := by simp
  have h₂ (j : Fin a) : c+b ≤ (Fin.natAdd (c+b) j).val := by simp
  simp only [h₁,h₂,and_false,and_true,ite_false,prod_const_one,one_mul,prod_const,
    card_univ,Fintype.card_fin]
  split <;> simp_all

theorem frame_sign (a b c : ℕ) :
    (framePerm a b c).sign = (-1:ℤˣ)^(a*b) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  simp_rw [frame_inversions]
  rw [Fin.prod_univ_add,Fin.prod_univ_add]
  simp only [Fin.val_castAdd,Fin.val_natAdd]
  have h₁ (i : Fin c) : ¬ c ≤ i.val := not_le.mpr i.isLt
  have h₂ (i : Fin b) : c ≤ c+i.val ∧ c+i.val < c+b := by omega
  have h₃ (i : Fin a) : ¬ c+b+i.val < c+b := by omega
  simp [h₁,h₂,h₃,pow_mul]

end TilingBoxes
