module

public import TilingBoxes.PrimaryData
public import TilingBoxes.OrderValuation

@[expose] public section
noncomputable section
namespace TilingBoxes
open Module Finset

def peak (a b c p : ℕ) : ℕ :=
  (activePowers a b c p).sup fun j ↦ level a b c (p^j)

def second (a b c p : ℕ) : ℕ :=
  (∑ j ∈ activePowers a b c p, level a b c (p^j)) - peak a b c p

theorem peak_rank (a b c p : ℕ) [Fact p.Prime] :
    finrank (ZMod p) (Tests (Presented a b c) p) = peak a b c p := by
  apply le_antisymm
  · apply rank_bound.mpr
    intro j hj
    by_cases hz : 0 < level a b c (p^j)
    · exact Finset.le_sup (f := fun k ↦ level a b c (p^k)) (active_iff.mpr ⟨hj,hz⟩)
    omega
  apply Finset.sup_le
  intro j hj
  exact (rank_bound.mp le_rfl) j (active_iff.mp hj).1

theorem primary_classification {a : ℕ} (ha : 0 < a) (b c p : ℕ) [Fact p.Prime]
    (ht : (activePowers a b c p).card ≤ 2) :
    let v := peak a b c p
    let u := second a b c p
    u ≤ v ∧ Nonempty (Primary (Presented a b c) p ≃+
      (Fin (v-u) → ZMod p) × (Fin u → ZMod (p^2))) := by
  have : Finite (Presented a b c) := finite_presented a b c
  let n := (Polynomial.eval 1 (smithProduct a b c a)).natAbs
  have hn : n ≠ 0 := Int.natAbs_ne_zero.mpr
    (ne_zero_of_dvd_ne_zero (Int.ofNat_ne_zero.mpr (Lpos _).ne') (last_dvd_lcm a b c))
  have hk : ∀ x : Presented a b c, n • x = 0 := by
    intro x
    exact natAbs_nsmul_eq_zero.mpr ((exponent_bound ha b c).1 x)
  have hv : n.factorization p ≤ 2 := (exponent_valuation a b c p).trans_le ht
  obtain ⟨r,s,hr,hs,e⟩ := primary_data hn hk hv
  rw [peak_rank] at hr
  rw [order_valuation] at hs
  have h₁ : second a b c p = s := by unfold second; omega
  have h₂ : peak a b c p - second a b c p = r := by omega
  dsimp only
  rw [h₂,h₁]
  exact ⟨by omega,e⟩

theorem two_active_of_cube (a b c p : ℕ) [hp : Fact p.Prime] (h : a + b + c - 1 < p ^ 3) :
    (activePowers a b c p).card ≤ 2 := by
  have hs : activePowers a b c p ⊆ Icc 1 2 := by
    intro j hj
    obtain ⟨hj,hz⟩ := active_iff.mp hj
    obtain ⟨_,hu⟩ := active_range (pow_pos hp.out.pos _) hz
    refine mem_Icc.mpr ⟨hj,?_⟩
    by_contra! hgt
    have := pow_le_pow_right₀ hp.out.one_lt.le (show 3 ≤ j by omega)
    omega
  exact (card_le_card hs).trans (by decide)

end TilingBoxes
