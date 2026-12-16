module

public import TilingBoxes.GapCounts
public import Mathlib.Algebra.Ring.Associated

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Finset

theorem diff_prod {m n L : ℕ} (hlt : n < m) (hm : m ≤ L) :
    (X^m - X^n : ℤ[X]) =
    X^n * ∏ d ∈ Icc 1 L, (cyclotomic d ℤ)^(if n%d = m%d then 1 else 0 : ℕ) := by
  have he : (Icc 1 L).filter (fun d ↦ n%d = m%d) = (m-n).divisors := by
    ext d
    simp only [mem_filter,mem_Icc,Nat.mem_divisors]
    change (1 ≤ d ∧ d ≤ L) ∧ n ≡ m [MOD d] ↔ _
    rw [Nat.modEq_iff_dvd' hlt.le]
    have hp : 0 < m-n := by omega
    exact ⟨fun h ↦ ⟨h.2,hp.ne'⟩,fun h ↦
      ⟨⟨Nat.pos_of_dvd_of_pos h.1 hp,(Nat.le_of_dvd hp h.1).trans (by omega)⟩,h.1⟩⟩
  have heq (d : ℕ) : (cyclotomic d ℤ)^(if n%d = m%d then 1 else 0 : ℕ) =
      (if n%d = m%d then cyclotomic d ℤ else 1) := by split <;> simp
  simp_rw [heq]
  rw [← prod_filter,he,prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < m-n),mul_sub,
      mul_one,← pow_add,Nat.add_sub_of_le hlt.le]

theorem assoc_diff {m n L : ℕ} (hne : m ≠ n) (hm : m ≤ L) (hn : n ≤ L) :
    Associated (X^m-X^n : ℤ[X])
      (X^(min m n) * ∏ d ∈ Icc 1 L, (cyclotomic d ℤ)^(if n%d = m%d then 1 else 0 : ℕ)) := by
  rcases lt_or_gt_of_ne hne with h|h
  · rw [min_eq_left h.le,← neg_sub,diff_prod h hn]
    apply Associated.neg_left
    have he (d : ℕ) : (if m%d = n%d then 1 else 0 : ℕ) =
        (if n%d = m%d then 1 else 0) := by simp [eq_comm]
    simp_rw [he]
    exact Associated.refl _
  · rw [min_eq_right h.le,diff_prod h hm]

def nodeProduct (a b c : ℕ) (j : Fin (c + b)) (r : ℕ) : ℤ[X] :=
  ∏ i ∈ univ.erase j, (X^r - X^(outsideExp a c i.val))

def shiftDegree (a b c : ℕ) (j : Fin (c + b)) (r : ℕ) : ℕ :=
  ∑ i ∈ univ.erase j, min r (outsideExp a c i.val)

theorem node_assoc (a b c : ℕ) (j : Fin (c + b)) {r : ℕ} (hr : r < a + b + c)
    (hne : ∀ i : Fin (c+b), i ≠ j → r ≠ outsideExp a c i.val) :
    Associated (nodeProduct a b c j r)
      (X^(shiftDegree a b c j r) * ∏ d ∈ Icc 1 (a+b+c-1), cyclotomic d ℤ ^ hitWithout a b c j r d) := by
  let f (i : Fin (c+b)) := (X:ℤ[X])^r-X^(outsideExp a c i.val)
  let g (i : Fin (c+b)) := (X:ℤ[X])^(min r (outsideExp a c i.val)) *
      ∏ d ∈ Icc 1 (a+b+c-1), cyclotomic d ℤ ^ (if outsideExp a c i.val % d = r%d then 1 else 0 : ℕ)
  have hg (i : Fin (c+b)) (hi : i ∈ univ.erase j) : Associated (f i) (g i) :=
    assoc_diff (hne i (mem_erase.mp hi).1) (by omega) (by unfold outsideExp;split <;> omega)
  have he : Associated (nodeProduct a b c j r) (∏ i ∈ univ.erase j, g i) :=
    associated_of_dvd_dvd (prod_dvd_prod_of_dvd f g fun i hi ↦ (hg i hi).dvd)
      (prod_dvd_prod_of_dvd g f fun i hi ↦ (hg i hi).symm.dvd)
  unfold g at he
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_comm] at he
  simp only [prod_pow_eq_pow_sum] at he
  exact he

end TilingBoxes
