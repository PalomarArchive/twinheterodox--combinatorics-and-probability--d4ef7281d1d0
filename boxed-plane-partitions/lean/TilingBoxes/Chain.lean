module

public import TilingBoxes.Interval
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

@[expose] public section
namespace TilingBoxes
open Polynomial

/-- The cyclotomic indices vanishing in a field form a divisibility chain.
This also handles residue characteristic zero. -/
theorem root_chain {K : Type*} [CommRing K] [IsDomain K] (z : K) {d e : ℕ}
    (hd : 0 < d) (he : 0 < e) (hzd : (cyclotomic d K).IsRoot z)
    (hze : (cyclotomic e K).IsRoot z) : d ∣ e ∨ e ∣ d := by
  let p := ringChar K
  rcases CharP.char_is_prime_or_zero K p with hp|hp
  · let : Fact p.Prime := ⟨hp⟩
    obtain ⟨i,m,hm,hi⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' p hp.ne_one
    obtain ⟨j,n,hn,hj⟩ := Nat.exists_eq_pow_mul_and_not_dvd he.ne' p hp.ne_one
    let : NeZero (m:K) := ⟨mt (CharP.cast_eq_zero_iff K p m).mp hm⟩
    let : NeZero (n:K) := ⟨mt (CharP.cast_eq_zero_iff K p n).mp hn⟩
    rw [hi,isRoot_cyclotomic_prime_pow_mul_iff_of_charP] at hzd
    rw [hj,isRoot_cyclotomic_prime_pow_mul_iff_of_charP] at hze
    have hmn : m = n := hzd.unique hze
    rw [hi,hj,hmn]
    rcases le_total i j with h|h
    · exact Or.inl (Nat.mul_dvd_mul (pow_dvd_pow p h) (dvd_refl n))
    · exact Or.inr (Nat.mul_dvd_mul (pow_dvd_pow p h) (dvd_refl n))
  · have hn (k : ℕ) (hk : 0 < k) : NeZero (k:K) :=
      ⟨fun h ↦ hk.ne' (zero_dvd_iff.mp (hp ▸ (CharP.cast_eq_zero_iff K p k).mp h))⟩
    let := hn d hd
    let := hn e he
    rw [isRoot_cyclotomic_iff] at hzd hze
    exact Or.inl (dvd_of_eq (hzd.unique hze))

end TilingBoxes
