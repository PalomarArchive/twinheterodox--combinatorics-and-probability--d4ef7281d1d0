module

public import TilingBoxes.Generators
public import Mathlib.GroupTheory.Torsion
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section
noncomputable section
namespace TilingBoxes
open Module
variable {G : Type*} [AddCommGroup G] {p m t : ℕ}

universe u

abbrev Primary (G : Type u) [AddCommGroup G] (p : ℕ) :=
  (AddCommGroup.primaryComponent G p).toIntSubmodule

theorem coprime_kill (x : G) (hm : p.Coprime m) (hp : p • x = 0) (hx : m • x = 0) :
    x = 0 := by
  obtain ⟨u,v,hu⟩ := Nat.isCoprime_iff_coprime.mpr hm
  calc
    x = (u*(p:ℤ)+v*(m:ℤ)) • x := by rw [hu,one_smul]
    _ = 0 := by rw [add_smul,mul_smul,mul_smul,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,
                    hp,hx,smul_zero,smul_zero,zero_add]

theorem primary_kill (hm : p.Coprime m) (h : ∀ x : G, (p^t*m) • x = 0)
    (x : G) (hx : x ∈ Primary G p) : p^t • x = 0 := by
  obtain ⟨j,hj⟩ : ∃ j : ℕ, p^j • x = 0 := hx
  apply coprime_kill _ (hm.pow_left j)
  · rw [smul_comm,hj,smul_zero]
  rw [smul_comm,← mul_smul,h]

theorem primary_split (hm : p.Coprime m) (h : ∀ x : G, (p^t*m) • x = 0) :
    ∃ Q : Submodule ℤ G, IsCompl (Primary G p) Q ∧ ∀ x : Q, m • x = 0 := by
  let Q := LinearMap.ker (m • LinearMap.id : G →ₗ[ℤ] G)
  refine ⟨Q,⟨Submodule.disjoint_def.mpr ?_,?_⟩, fun x ↦ Subtype.ext x.property⟩
  · intro x hx hy
    obtain ⟨j,hj⟩ : ∃ j : ℕ, p^j • x = 0 := hx
    exact coprime_kill _ (hm.pow_left j) hj hy
  · rw [codisjoint_iff,eq_top_iff]
    intro x _
    obtain ⟨u,v,hu⟩ := Nat.isCoprime_iff_coprime.mpr (hm.pow_left t)
    apply Submodule.mem_sup.mpr
    refine ⟨v • m • x,?_,u • p^t • x,?_,?_⟩
    · change ∃ j : ℕ, p^j • (v • m • x) = 0
      exact ⟨t,by rw [smul_comm,← mul_smul,h,smul_zero]⟩
    · change m • (u • p^t • x) = 0
      rw [smul_comm,smul_comm m,← mul_smul,h,smul_zero]
    rw [add_comm,← Nat.cast_smul_eq_nsmul ℤ,← Nat.cast_smul_eq_nsmul ℤ m,
      ← mul_smul,← mul_smul,← add_smul,hu,one_smul]

theorem primary_card_val [hp : Fact p.Prime] [Finite G]
    {Q : Submodule ℤ G} (h : IsCompl (Primary G p) Q) (hm : p.Coprime m)
    (hq : ∀ x : Q, m • x = 0) :
    (Nat.card G).factorization p = (Nat.card (Primary G p)).factorization p := by
  have hc : ¬p ∣ Nat.card Q := by
    intro hd
    obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' p hd
    have hs := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hq x)
    rw [hx] at hs
    exact (hp.out.coprime_iff_not_dvd.mp hm) hs
  rw [Nat.card_congr (Submodule.prodEquivOfIsCompl _ _ h).symm.toEquiv, Nat.card_prod,
    Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hc,add_zero]

theorem primary_rank [Fact p.Prime] {Q : Submodule ℤ G} (h : IsCompl (Primary G p) Q)
    (hm : p.Coprime m) (hq : ∀ x : Q, m • x = 0) :
    finrank (ZMod p) (Tests G p) = finrank (ZMod p) (Tests (Primary G p) p) := by
  let P := Primary G p
  let e := Submodule.prodEquivOfIsCompl P Q h
  let r : Tests G p →ₗ[ZMod p] Tests P p :=
    { toFun := fun f ↦ f.comp P.subtype
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective r := by
    apply (injective_iff_map_eq_zero r).mpr
    intro f hf
    ext x
    obtain ⟨⟨y,z⟩,rfl⟩ := e.surjective x
    change f (y.val + z.val) = 0
    have hy : f y.val = 0 := DFunLike.congr_fun hf y
    rw [map_add,hy,zero_add]
    apply coprime_kill _ hm
    · simp [nsmul_eq_mul]
    rw [← map_nsmul,show m • z.val = 0 from congrArg Subtype.val (hq z),map_zero]
  have hs : Function.Surjective r := by
    intro f
    refine ⟨f.comp ((LinearMap.fst ℤ P Q).comp e.symm.toLinearMap), ?_⟩
    ext x
    change f (e.symm x.val).1 = f x
    rw [Submodule.prodEquivOfIsCompl_symm_apply_left]
  exact (LinearEquiv.ofBijective r ⟨hi,hs⟩).finrank_eq

end TilingBoxes
