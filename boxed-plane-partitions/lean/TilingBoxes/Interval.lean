module

public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
namespace TilingBoxes
open Finset

/-- At a cyclotomic index d, a good index gives no carry in k + (N-k). -/
def Good (N k d : ℕ) : Prop := k % d ≤ N % d

instance (N k d : ℕ) : Decidable (Good N k d) := by
  unfold Good
  infer_instance

variable {N l u d : ℕ}

private theorem endpoint (hd : 0 < d) (hg : ∃ k ∈ Icc l u, Good N k d)
    (hb : ∃ k ∈ Icc l u, ¬Good N k d) :
    ∃ k ∈ Icc l u, ∀ e : ℕ, e ∣ d → Good N k e := by
  obtain ⟨k,hk,hg⟩ := hg
  obtain ⟨b,hb,hbad⟩ := hb
  rw [mem_Icc] at hk hb
  unfold Good at hg hbad
  let x := d * (k/d)
  have hx : x + k%d = k := Nat.div_add_mod k d
  have hdx : d ∣ x := dvd_mul_right ..
  have hout : b < x ∨ x + N%d < b := by
    by_contra! h
    have he : b%d = b-x := by
      calc
        _ = (x + (b-x))%d := by rw [Nat.add_sub_of_le h.1]
        _ = b-x := by
          rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hdx,zero_add,Nat.mod_mod,
            Nat.mod_eq_of_lt (show b-x < d by have := Nat.mod_lt N hd; omega)]
    omega
  rcases hout with h|h
  · refine ⟨x,mem_Icc.mpr (by omega),fun e he ↦ ?_⟩
    simp [Good,Nat.mod_eq_zero_of_dvd (he.trans hdx)]
  · refine ⟨x + N%d,mem_Icc.mpr (by omega),fun e he ↦ ?_⟩
    simp [Good,Nat.add_mod,Nat.mod_eq_zero_of_dvd (he.trans hdx),Nat.mod_mod_of_dvd _ he]

/-- One index in a consecutive interval minimizes the carry simultaneously
along any finite chain of divisors. -/
theorem common_minimum (N : ℕ) (hlu : l ≤ u) (S : Finset ℕ)
    (hp : ∀ d ∈ S, 0 < d) (hchain : ∀ d ∈ S, ∀ e ∈ S, d ∣ e ∨ e ∣ d) :
    ∃ k ∈ Icc l u, ∀ d ∈ S, (∃ i ∈ Icc l u, Good N i d) → Good N k d := by
  classical
  let M := S.filter fun d ↦ (∃ i ∈ Icc l u, Good N i d) ∧ (∃ i ∈ Icc l u, ¬Good N i d)
  by_cases h : M.Nonempty
  · let m := M.max' h
    have hm : m ∈ M := max'_mem M h
    obtain ⟨hS,hg,hb⟩ := mem_filter.mp hm
    obtain ⟨k,hk,hk'⟩ := endpoint (hp _ hS) hg hb
    refine ⟨k,hk,fun d hd hg' ↦ ?_⟩
    by_contra hbad
    have hdM : d ∈ M := mem_filter.mpr ⟨hd,hg',k,hk,hbad⟩
    apply hbad
    apply hk'
    rcases hchain d hd m hS with hdm|hmd
    · exact hdm
    · exact dvd_of_eq (le_antisymm (le_max' _ _ hdM) (Nat.le_of_dvd (hp d hd) hmd))
  · have hl := mem_Icc.mpr ⟨le_refl l,hlu⟩
    refine ⟨l,hl,fun d hd hg ↦ ?_⟩
    by_contra hbad
    exact h ⟨d,mem_filter.mpr ⟨hd,hg,l,hl,hbad⟩⟩

end TilingBoxes
