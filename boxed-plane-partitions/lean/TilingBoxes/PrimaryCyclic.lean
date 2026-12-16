module

public import TilingBoxes.Primary
public import Mathlib.GroupTheory.FiniteAbelian.Basic

@[expose] public section
noncomputable section
namespace TilingBoxes
open Module
variable {G : Type*} [AddCommGroup G] {p : ℕ}

theorem small_cyclic [Finite G] [hp : Fact p.Prime] (h : ∀ x : G, p^2 • x = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℕ), (∀ i, n i = p ∨ n i = p^2) ∧
      Nonempty (G ≃+ ((i : ι) → ZMod (n i))) := by
  classical
  obtain ⟨ι,fi,n,hn,⟨f⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let e : G ≃+ ((i : ι) → ZMod (n i)) := f.trans (DirectSum.addEquivProd _)
  refine ⟨ι,fi,n,?_,⟨e⟩⟩
  intro i
  have hi := h (e.symm (Pi.single i 1))
  apply_fun e at hi
  rw [map_nsmul,AddEquiv.apply_symm_apply,map_zero] at hi
  have hnz := congrFun hi i
  simp only [Pi.smul_apply, Pi.single_eq_same,nsmul_eq_mul,mul_one,Pi.zero_apply] at hnz
  obtain ⟨j,hj,hval⟩ := (Nat.dvd_prime_pow hp.out).mp ((ZMod.natCast_eq_zero_iff _ _).mp hnz)
  have hbig := hn i
  interval_cases j <;> simp_all only [pow_zero,lt_self_iff_false,pow_one,true_or,or_true]

theorem coordinate_rank [Fact p.Prime] {ι : Type} [Fintype ι] {n : ι → ℕ}
    (hn : ∀ i, p ∣ n i) (hz : ∀ i, 0 < n i)
    (e : G ≃+ ((i : ι) → ZMod (n i))) :
    finrank (ZMod p) (Tests G p) = Fintype.card ι := by
  classical
  let v := fun i ↦ e.symm (Pi.single i 1)
  let r : Tests G p →ₗ[ZMod p] (ι → ZMod p) :=
    { toFun := fun f i ↦ f (v i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective r := by
    apply (injective_iff_map_eq_zero r).mpr
    intro f hf
    ext x
    have hx : x = ∑ i, (e x i).val • v i := by
      apply e.injective
      rw [map_sum]
      ext j
      have : NeZero (n j) := ⟨(hz j).ne'⟩
      rw [Finset.sum_apply,Finset.sum_eq_single j]
      · simp [v,nsmul_eq_mul]
      · intro i _ hij
        simp [v,Ne.symm hij]
      simp
    have hv : ∀ i, f (v i) = 0 := fun i ↦ congrFun hf i
    rw [hx,map_sum]
    simp [map_nsmul,hv]
  have hs : Function.Surjective r := by
    intro z
    let g (i : ι) : G →+ ZMod p :=
      (ZMod.castHom (hn i) (ZMod p)).toAddMonoidHom.comp
        ((Pi.evalAddMonoidHom _ i).comp e.toAddMonoidHom)
    refine ⟨∑ i, z i • (g i).toIntLinearMap, ?_⟩
    ext j
    change (∑ i, z i • (g i).toIntLinearMap) (v j) = z j
    rw [LinearMap.sum_apply]
    refine (Finset.sum_eq_single j ?_ (by simp)).trans ?_
    · intro i _ hij
      change z i * (ZMod.castHom (hn i) (ZMod p)) (e (v j) i) = 0
      simp [v,hij]
    change z j * (ZMod.castHom (hn j) (ZMod p)) (e (v j) j) = z j
    rw [show e (v j) = Pi.single j 1 from e.apply_symm_apply _,Pi.single_eq_same,map_one,mul_one]
  simpa using (LinearEquiv.ofBijective r ⟨hi,hs⟩).finrank_eq

theorem split_coordinates {ι : Type} [Fintype ι] {n : ι → ℕ}
    (hn : ∀ i, n i = p ∨ n i = p ^ 2)
    (e : G ≃+ ((i : ι) → ZMod (n i))) :
    ∃ r s : ℕ, r+s = Fintype.card ι ∧
      Nonempty (G ≃+ (Fin r → ZMod p) × (Fin s → ZMod (p^2))) := by
  classical
  let P := fun i ↦ n i = p
  let S := {i // P i}
  let T := {i // ¬ P i}
  let split : ((i : ι) → ZMod (n i)) ≃+
      ((i : S) → ZMod (n i.val)) × ((i : T) → ZMod (n i.val)) :=
    { Equiv.piEquivPiSubtypeProd P (fun i ↦ ZMod (n i)) with
      map_add' := by intros; rfl }
  let e₁ : ((i : S) → ZMod (n i.val)) ≃+ (S → ZMod p) :=
    AddEquiv.piCongrRight fun i ↦ (ZMod.ringEquivCongr i.property).toAddEquiv
  let e₂ : ((i : T) → ZMod (n i.val)) ≃+ (T → ZMod (p^2)) :=
    AddEquiv.piCongrRight fun i ↦
      (ZMod.ringEquivCongr ((hn i.val).resolve_left i.property)).toAddEquiv
  refine ⟨Fintype.card S, Fintype.card T, ?_, ⟨e.trans (split.trans ((e₁.trans
    (AddEquiv.arrowCongr (Fintype.equivFin S) (AddEquiv.refl _))).prodCongr
    (e₂.trans (AddEquiv.arrowCongr (Fintype.equivFin T) (AddEquiv.refl _)))))⟩⟩
  · have := Fintype.card_subtype_le P
    unfold S T
    rw [Fintype.card_subtype_compl P]
    omega

end TilingBoxes
