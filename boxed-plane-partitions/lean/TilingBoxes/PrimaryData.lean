module

public import TilingBoxes.PrimaryCyclic
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section
noncomputable section
namespace TilingBoxes
open Module
variable {G : Type*} [AddCommGroup G] {p : ℕ}

theorem two_power_data [Finite G] [hp : Fact p.Prime] (h : ∀ x : G, p^2 • x = 0) :
    ∃ r s : ℕ, r+s = finrank (ZMod p) (Tests G p) ∧
      r+2*s = (Nat.card G).factorization p ∧
      Nonempty (G ≃+ (Fin r → ZMod p) × (Fin s → ZMod (p^2))) := by
  obtain ⟨ι,fi,n,hn,⟨e⟩⟩ := small_cyclic h
  obtain ⟨r,s,hr,⟨f⟩⟩ := split_coordinates hn e
  have hd : ∀ i, p ∣ n i := by
    intro i
    rcases hn i with h₁|h₂
    · rw [h₁]
    rw [h₂,pow_two]
    exact dvd_mul_right _ _
  have hz : ∀ i, 0 < n i := by
    intro i
    rcases hn i with h₁|h₂
    · rw [h₁];exact hp.out.pos
    rw [h₂];exact pow_pos hp.out.pos _
  refine ⟨r,s,hr.trans (coordinate_rank hd hz e).symm,?_,⟨f⟩⟩
  rw [Nat.card_congr f.toEquiv,Nat.card_prod,Nat.card_fun,Nat.card_fun,Nat.card_zmod,
    Nat.card_zmod,Nat.card_fin,Nat.card_fin,← pow_mul,← pow_add,Nat.factorization_pow_self hp.out]

theorem primary_data [Finite G] [hp : Fact p.Prime] {n : ℕ} (hn : n ≠ 0)
    (hk : ∀ x : G, n • x = 0) (hv : n.factorization p ≤ 2) :
    ∃ r s : ℕ, r+s = finrank (ZMod p) (Tests G p) ∧
      r+2*s = (Nat.card G).factorization p ∧
      Nonempty (Primary G p ≃+ (Fin r → ZMod p) × (Fin s → ZMod (p^2))) := by
  let m := n / p ^ n.factorization p
  have hm : p.Coprime m := Nat.coprime_ordCompl hp.out hn
  have h : ∀ x : G, (p^n.factorization p*m) • x = 0 := by
    intro x
    rw [show p^n.factorization p*m = n from Nat.ordProj_mul_ordCompl_eq_self n p]
    exact hk x
  obtain ⟨Q,hQ,hq⟩ := primary_split hm h
  rw [primary_rank hQ hm hq,primary_card_val hQ hm hq]
  apply two_power_data
  intro x
  obtain ⟨d,hd⟩ := pow_dvd_pow p hv
  apply Subtype.ext
  change p^2 • x.val = (0:G)
  rw [hd,mul_comm,mul_smul,primary_kill hm h _ x.property,smul_zero]

end TilingBoxes
