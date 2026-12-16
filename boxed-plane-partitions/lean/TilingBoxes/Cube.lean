module

public import TilingBoxes.TriangleResults
public import TilingBoxes.Order

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial

theorem cyclic_order {a b c : ℕ} (h : IsAddCyclic (TriangleGroup a b c)) :
    Nonempty (TriangleGroup a b c ≃+ ZMod (eval 1 (volume a b c)).natAbs) := by
  have hc := (Nat.card_congr (triangleEquiv a b c).toEquiv).trans (group_order a b c)
  rw [← hc]
  exact ⟨(zmodAddCyclicAddEquiv h).symm⟩

theorem full_cube_level {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    n ≤ level n n n d ↔ d = 2*n := by
  constructor
  · intro h
    have := Nat.mod_le n d
    simp only [level,le_min_iff] at h
    omega
  rintro rfl
  simp only [level,Nat.mod_eq_of_lt (show n < 2*n by omega),le_min_iff]
  omega

theorem cube_generators (n : ℕ) (hn : 0 < n) :
    Generated (TriangleGroup n n n) n ∧
      (¬Generated (TriangleGroup n n n) (n-1) ↔ ∃ k : ℕ, n = 2^k) := by
  rw [triangle_generators,triangle_generators]
  refine ⟨fun p _ j _ ↦ (level_upper n n n (p^j)).trans (min_le_left _ _),?_⟩
  constructor
  · intro h
    push Not at h
    obtain ⟨p,hp,j,hj,he⟩ := h
    have hv := (full_cube_level hn (pow_pos hp.pos j)).mp (by omega)
    have hd : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ p^j by rw [hv];simp)
    have h₂ := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    subst p
    obtain _|j := j
    · omega
    rw [pow_succ',Nat.mul_right_inj (by decide : (2:ℕ) ≠ 0)] at hv
    exact ⟨j,hv.symm⟩
  · rintro ⟨k,rfl⟩ h
    have hl := h 2 Nat.prime_two (k+1) (by omega)
    have hu := (full_cube_level hn (pow_pos Nat.prime_two.pos (k+1))).mpr (pow_succ' _ _)
    omega

end TilingBoxes
