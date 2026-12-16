module

public import TilingBoxes.OrdinaryPrimary
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
noncomputable section
namespace TilingBoxes
open Module
universe u
variable (G : Type u) [AddCommGroup G] (p : ℕ)

def multiples : Submodule ℤ G := LinearMap.range (p • LinearMap.id : G →ₗ[ℤ] G)

theorem killed_mod (x : G ⧸ multiples G p) : p • x = 0 := by
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.Quotient.mk_smul,Submodule.Quotient.mk_eq_zero]
  exact ⟨v,rfl⟩

theorem dual_rank (V : Type*) [AddCommGroup V] [Fact p.Prime] [Module (ZMod p) V] :
    finrank (ZMod p) (Tests V p) = finrank (ZMod p) V := by
  let e : Tests V p ≃ₗ[ZMod p] Module.Dual (ZMod p) V :=
    { toFun := fun f ↦ f.toAddMonoidHom.toZModLinearMap p
      invFun := fun f ↦ f.toAddMonoidHom.toIntLinearMap
      left_inv := by intro; rfl
      right_inv := by intro; rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  rw [e.finrank_eq, Subspace.dual_finrank_eq]

theorem basis_iso (V : Type*) [AddCommGroup V] [Fact p.Prime] [Module (ZMod p) V] [Finite V] :
    Nonempty (V ≃+ (Fin (finrank (ZMod p) V) → ZMod p)) := by
  let _ := Fintype.ofFinite V
  have : Module.Finite (ZMod p) V := ⟨⟨Finset.univ,by simp⟩⟩
  exact ⟨(Module.finBasis (ZMod p) V).equivFun.toAddEquiv⟩

theorem quotient_rank [Finite G] [Fact p.Prime] :
    Nonempty ((G ⧸ multiples G p) ≃+ (Fin (finrank (ZMod p) (Tests G p)) → ZMod p)) := by
  let Q := G ⧸ multiples G p
  let q := (multiples G p).mkQ
  let r : Tests Q p →ₗ[ZMod p] Tests G p :=
    { toFun := fun f ↦ f.comp q
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective r := by
    intro f g he
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := (multiples G p).mkQ_surjective x
    exact DFunLike.congr_fun he v
  have hs : Function.Surjective r := by
    intro f
    have hk : multiples G p ≤ LinearMap.ker f := by
      rintro _ ⟨x,rfl⟩
      change f (p • x) = 0
      rw [map_nsmul,nsmul_eq_mul]
      simp
    exact ⟨(multiples G p).liftQ f hk,rfl⟩
  have hr := (LinearEquiv.ofBijective r ⟨hi,hs⟩).finrank_eq
  let : Module (ZMod p) Q := AddCommGroup.zmodModule (killed_mod G p)
  have : Finite Q := Finite.of_surjective _ (multiples G p).mkQ_surjective
  rw [← hr,dual_rank p Q]
  exact basis_iso p Q

theorem ordinary_rank (a b c p : ℕ) [Fact p.Prime] :
    Nonempty (((Presented a b c) ⧸ multiples (Presented a b c) p) ≃+
      (Fin (peak a b c p) → ZMod p)) := by
  have : Finite (Presented a b c) := finite_presented a b c
  rw [← peak_rank]
  exact quotient_rank _ p

end TilingBoxes
