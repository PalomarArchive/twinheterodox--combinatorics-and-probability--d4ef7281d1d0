module

public import Letac.Systems

@[expose] public section
noncomputable section
namespace Letac.Packed

/-- The first n entries are the interior weights in nondecreasing order.
The last entry closes the list at one. -/
structure Data (n : ℕ) where
  a : ℝ
  ha : 0 < a ∧ a < 1
  d : ℕ → ℝ
  pos : ∀ i < n, 0 < d i
  small : ∀ i < n, d i < 1
  sorted : ∀ i j, i ≤ j → j < n → d i ≤ d j
  last : d n = 1

variable {n : ℕ} (D : Data n)

def Data.gap (i : ℕ) := if i=0 then D.d 0 else D.d i - D.d (i-1)
def Data.t := D.a / (1-D.a)

theorem Data.tp : 0 < D.t := div_pos D.ha.1 (sub_pos.mpr D.ha.2)

theorem Data.pivot : D.t = (1 + D.t)*D.a := by
  have eq := div_mul_cancel₀ D.a (sub_pos.mpr D.ha.2).ne'
  unfold Data.t
  linarith

theorem Data.outside {i : ℕ} (h : i=0 ∨ i=n) : 0 < D.gap i := by
  unfold Data.gap
  split
  · by_cases he : n=0
    · rw [← he,D.last];exact zero_lt_one
    · exact D.pos _ (by omega)
  · rw [show i=n by omega,D.last]
    exact sub_pos.mpr (D.small _ (by omega))

theorem Data.nn {i : ℕ} (h : i ≤ n) : 0 ≤ D.gap i := by
  by_cases he : i=0 ∨ i=n
  · exact (D.outside he).le
  · unfold Data.gap
    split
    · omega
    exact sub_nonneg.mpr (D.sorted _ _ (by omega) (by omega))

def Data.basis : Basis (n+1) where
  v i := D.t^(i/(n+1)) * D.gap (i%(n+1))
  nn i := mul_nonneg (pow_pos D.tp _).le (D.nn (Nat.le_of_lt_succ (Nat.mod_lt i (by omega))))
  positive i h := mul_pos (pow_pos D.tp _) (D.outside (by simpa using h))
  ratio := D.t
  next i := by rw [Nat.add_mod_right,Nat.add_div_right _ (by omega),pow_succ',mul_assoc]

theorem Data.digitVal {i : ℕ} (h : i ≤ n) : D.basis.v i = D.gap i := by
  change D.t^(i/(n+1)) * D.gap (i%(n+1)) = _
  rw [Nat.div_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),pow_zero,one_mul]

theorem Data.initial {i : ℕ} (hi : i ≤ n) :
    Enc D.basis.v (i+1) (initialSum i) (D.d i) := by
  induction i with
  | zero =>
    have e := digit D.basis 0
    rw [D.digitVal hi,Data.gap] at e
    simpa [initialSum] using e
  | succ i ih =>
    have e := digit D.basis (i+1)
    rw [D.digitVal hi,Data.gap] at e
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at e
    have h := (ih (by omega)).add e
    rw [add_sub_cancel] at h
    exact h

def Data.weight (S : List ℕ) := (S.map D.d).sum

theorem Data.subset (S : List ℕ) (hs : ∀ i ∈ S, i<n) :
    Enc D.basis.v (S.length*n) (sub S) (D.weight S) := by
  induction S with
  | nil => simp [sub,Data.weight];exact Enc.zero ..
  | cons i js ih =>
    have hi := hs i (by simp)
    have hj := (D.initial (i := i) (by omega)).weaken (n := n) (by omega)
    have hh := hj.add (ih (fun k hk ↦ hs _ (List.mem_cons_of_mem _ hk)))
    simpa only [Data.weight,sub,List.map_cons,List.sum_cons,List.length_cons,
      Nat.succ_mul,Nat.add_comm (js.length*n)] using hh

theorem Enc.sub {v : ℕ → ℝ} {m k : ℕ} {x y : ℤ} {a b : ℝ}
    (h : Enc v m x a) (g : Enc v k y b) : Enc v (m+k) (x-y) (a-b) := by
  have z := g.mul (-1)
  simp only [Int.natAbs_neg,Int.natAbs_one,one_mul,neg_one_mul,Int.cast_neg,Int.cast_one] at z
  exact h.add z

theorem Data.cert {m k : ℕ} {x y : ℤ} {a b : ℝ}
    (hc : Enc D.basis.v m x a) (hd : Enc D.basis.v k y b)
    (h : m+(m+k) ≤ 256) (he : (1+D.t)*a+D.t*b = 0) : Zero D.basis (block n x y) := by
  have ht := (hc.add hd).rescale D.t
  change Enc (fun i ↦ D.basis.ratio * D.basis.v i) _ _ _ at ht
  simp only [← D.basis.next] at ht
  have hs := Enc.pad (v := D.basis.v) (n+1) ht
  have h₂ : Enc D.basis.v 256 (block n x y) (a+D.t*(a+b)) := by
    exact (hc.add hs).weaken (by omega)
  rw [show a+D.t*(a+b) = 0 by linarith] at h₂
  exact h₂
end Letac.Packed
