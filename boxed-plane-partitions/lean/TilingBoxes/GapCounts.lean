module

public import TilingBoxes.CarlitzDet

@[expose] public section
namespace TilingBoxes
open Finset

private theorem count_hits (n r d : ℕ) (hd : 0 < d) :
    (∑ i ∈ range n, if i%d = r%d then 1 else 0) =
      n/d + (if r%d < n%d then 1 else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.succ_div]
    have hr := Nat.mod_lt r hd
    have hn := Nat.mod_lt n hd
    have he : (n+1)%d = (n%d+1)%d := by rw [Nat.mod_add_mod]
    simp only [Nat.dvd_iff_mod_eq_zero,he]
    by_cases h : n%d+1 = d
    · rw [h,Nat.mod_self]
      split_ifs <;> omega
    · rw [Nat.mod_eq_of_lt (show n%d+1 < d by omega)]
      clear ih he
      rw [ite_eq_right (Nat.succ_ne_zero (n%d))]
      rcases lt_trichotomy (r%d) (n%d) with h₁|h₁|h₁
      · rw [ite_eq_left h₁,ite_eq_right h₁.ne',ite_eq_left (by omega),add_zero]
      · rw [ite_eq_right (not_lt.mpr h₁.ge),ite_eq_left h₁.symm,ite_eq_left (by omega)]
      · rw [ite_eq_right h₁.not_gt,ite_eq_right h₁.ne,ite_eq_right (by omega)]

private theorem shift_hits (s n r d : ℕ) (hd : 0 < d) :
    let m := ∑ i ∈ range n, if (s+i)%d = r%d then 1 else 0
    n/d ≤ m ∧ m ≤ n/d+1 := by
  let y := d-s%d+r
  have hy : s+y ≡ r [MOD d] := by
    unfold y
    have he : s + (d-s%d+r) = (s/d+1)*d + r := by
      have := Nat.div_add_mod s d
      have := Nat.mod_lt s hd
      rw [add_mul,one_mul,mul_comm (s/d)]
      omega
    rw [he]
    simp [Nat.ModEq]
  have he (i : ℕ) : ((s+i)%d = r%d) ↔ i%d = y%d :=
    ⟨fun h ↦ Nat.ModEq.add_left_cancel' s ((show s+i ≡ r [MOD d] from h).trans hy.symm),
      fun h ↦ ((show i ≡ y [MOD d] from h).add_left s).trans hy⟩
  simp only [he,count_hits _ _ _ hd]
  split <;> omega

def hits (a b c r d : ℕ) : ℕ :=
  ∑ i : Fin (c + b), if outsideExp a c i.val % d = r%d then 1 else 0

theorem hits_bounds (a b c r d : ℕ) (hd : 0 < d) :
    c/d+b/d ≤ hits a b c r d ∧ hits a b c r d ≤ c/d+b/d+2 := by
  have he : hits a b c r d =
      (∑ i ∈ range c, if (0+i)%d = r%d then 1 else 0) +
      (∑ i ∈ range b, if (c+a+i)%d = r%d then 1 else 0) := by
    rw [hits,Fin.sum_univ_eq_sum_range (fun i ↦ if outsideExp a c i % d = r%d then 1 else 0),
      sum_range_add]
    congr 1
    · refine sum_congr rfl fun i hi ↦ ?_
      simp [outsideExp,mem_range.mp hi]
    · refine sum_congr rfl fun i hi ↦ ?_
      simp [outsideExp,show c+i+a = c+a+i by omega]
  rw [he]
  have h₁ := shift_hits 0 c r d hd
  have h₂ := shift_hits (c+a) b r d hd
  dsimp only at h₁ h₂
  omega

def hitWithout (a b c : ℕ) (j : Fin (c + b)) (r d : ℕ) : ℕ :=
  ∑ i ∈ univ.erase j, if outsideExp a c i.val % d = r%d then 1 else 0

theorem deleted_excess (a b c : ℕ) (j : Fin (c + b)) (r d : ℕ) (hd : 0 < d) :
    hitWithout a b c j (outsideExp a c j.val) d ≤ hitWithout a b c j r d + 1 := by
  let x := outsideExp a c j.val
  have h (s : ℕ) : hits a b c s d = hitWithout a b c j s d +
      (if x%d = s%d then 1 else 0) := (sum_erase_add _ _ (mem_univ j)).symm
  have h₁ := (hits_bounds a b c x d hd).2
  have h₂ := (hits_bounds a b c r d hd).1
  rw [h x,ite_eq_left rfl] at h₁
  rw [h r] at h₂
  change hitWithout a b c j x d ≤ _
  by_cases he : x%d = r%d
  · simp [hitWithout,he]
  · rw [ite_eq_right he] at h₂
    omega

end TilingBoxes
