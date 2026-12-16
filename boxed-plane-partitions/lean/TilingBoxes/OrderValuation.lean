module

public import TilingBoxes.Order

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Finset

theorem eval_valuation {p N : ℕ} [hp : Fact p.Prime] (m : ℕ → ℕ) (hm : m 1 = 0)
    (hn : eval 1 (∏ d ∈ Icc 1 N, cyclotomic d ℤ ^ m d) ≠ 0) :
    (eval 1 (∏ d ∈ Icc 1 N, cyclotomic d ℤ ^ m d)).natAbs.factorization p =
      ∑ j ∈ Icc 1 (Nat.log p N), m (p^j) := by
  let w (d : ℕ) := (eval 1 (cyclotomic d ℤ) ^ m d).natAbs
  have hw : (eval 1 (∏ d ∈ Icc 1 N, cyclotomic d ℤ ^ m d)).natAbs =
      ∏ d ∈ Icc 1 N, w d := by
    rw [eval_prod]
    simp only [eval_pow]
    exact map_prod Int.natAbsHom _ _
  have hz : ∏ d ∈ Icc 1 N, w d ≠ 0 := hw ▸ Int.natAbs_ne_zero.mpr hn
  rw [hw,Nat.factorization_prod_apply (prod_ne_zero_iff.mp hz)]
  let S := (Icc 1 (Nat.log p N)).image (fun j ↦ p^j)
  have hs : S ⊆ Icc 1 N := by
    intro d hd
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
    have hN : N ≠ 0 := by
      intro eq
      simp [eq] at h₂
      omega
    exact mem_Icc.mpr ⟨pow_pos hp.out.pos _,Nat.pow_le_of_le_log hN h₂⟩
  have h0 : ∀ d ∈ Icc 1 N, d ∉ S → (w d).factorization p = 0 := by
    intro d hd he
    by_cases h : ∃ q : ℕ, q.Prime ∧ ∃ k : ℕ, q^k = d
    · obtain ⟨q,hq,(_|k),rfl⟩ := h
      · simp [w,hm]
      have : Fact q.Prime := ⟨hq⟩
      have hne : p ≠ q := by
        rintro rfl
        exact he (mem_image.mpr ⟨k+1,mem_Icc.mpr ⟨by omega,
          Nat.le_log_of_pow_le hp.out.one_lt (mem_Icc.mp hd).2⟩, rfl⟩)
      simp only [w,eval_one_cyclotomic_prime_pow,Int.natAbs_pow,Int.natAbs_natCast]
      exact Nat.factorization_eq_zero_of_not_dvd fun hdiv ↦
        hne ((Nat.prime_dvd_prime_iff_eq hp.out hq).mp (hp.out.dvd_of_dvd_pow hdiv))
    · have hu := eval_one_cyclotomic_not_prime_pow (R := ℤ) (n := d)
        (fun hq k heq ↦ h ⟨_,hq,k,heq⟩)
      simp [w,hu]
  rw [← sum_subset hs h0]
  unfold S
  rw [sum_image (pow_right_strictMono₀ hp.out.one_lt).injective.injOn]
  refine sum_congr rfl ?_
  rintro (_|j) hj
  · simp at hj
  simp [w,eval_one_cyclotomic_prime_pow,hp.out.factorization_self]

def activePowers (a b c p : ℕ) : Finset ℕ :=
  (Icc 1 (Nat.log p (a+b+c))).filter (fun j ↦ 0 < level a b c (p^j))

theorem active_iff {a b c p j : ℕ} [hp : Fact p.Prime] :
    j ∈ activePowers a b c p ↔ 0 < j ∧ 0 < level a b c (p^j) := by
  rw [activePowers,mem_filter,mem_Icc]
  refine ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,?_⟩,h.2⟩⟩
  obtain ⟨_,hbound⟩ := active_range (pow_pos hp.out.pos _) h.2
  exact Nat.le_log_of_pow_le hp.out.one_lt (by omega)

theorem order_valuation (a b c p : ℕ) [Fact p.Prime] :
    (Nat.card (Presented a b c)).factorization p =
      ∑ j ∈ activePowers a b c p, level a b c (p^j) := by
  rw [group_order,volume,eval_valuation (level a b c) (by simp [level,Nat.mod_one]) (nonzero_volume a b c),
    activePowers,sum_filter]
  exact sum_congr rfl (fun j _ ↦ by split <;> omega)

theorem exponent_valuation (a b c p : ℕ) [Fact p.Prime] :
    (eval 1 (smithProduct a b c a)).natAbs.factorization p = (activePowers a b c p).card := by
  let m := fun d ↦ if 0 < level a b c d then 1 else 0
  have h : smithProduct a b c a = ∏ d ∈ Icc 1 (a+b+c), cyclotomic d ℤ ^ m d := by
    rw [smithProduct,prod_filter]
    refine prod_congr rfl fun d _ ↦ ?_
    unfold m
    split_ifs <;> first | omega | simp
  have hn : eval 1 (smithProduct a b c a) ≠ 0 :=
    ne_zero_of_dvd_ne_zero (Int.ofNat_ne_zero.mpr (Lpos _).ne') (last_dvd_lcm a b c)
  rw [h] at hn ⊢
  rw [eval_valuation m (by simp [m,level]) hn,activePowers]
  simp only [m,← sum_filter,sum_const,smul_eq_mul,mul_one]

end TilingBoxes
