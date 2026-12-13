module

public import Letac.Convolution
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Letac.Packed

/-- A signed digit expansion at base 2^24, with each coefficient bounded by m.
The value is evaluated against an independent sequence of real weights. -/
inductive Enc : (ℕ → ℝ) → ℕ → ℤ → ℝ → Prop where
  | zero (v m) : Enc v m 0 0
  | step {v : ℕ → ℝ} {m : ℕ} {z c : ℤ} {r : ℝ}
      (lo : -(m : ℤ) ≤ c) (hi : c ≤ m)
      (tail : Enc (fun i ↦ v (i+1)) m z r) :
      Enc v m (c + 16777216 * z) (c * v 0 + r)

variable {v : ℕ → ℝ} {m n : ℕ} {x y : ℤ} {a b : ℝ}

theorem Enc.weaken (h : Enc v m x a) (le : m ≤ n) : Enc v n x a := by
  induction h with
  | zero => exact .zero ..
  | step lo hi _ ih => exact .step (by omega) (by omega) (ih le)

theorem Enc.add (h : Enc v m x a) (g : Enc v n y b) : Enc v (m+n) (x+y) (a+b) := by
  induction h generalizing y b with
  | zero => simpa using g.weaken (Nat.le_add_left n _)
  | @step v m z c r lo hi ht ih =>
    cases g with
    | zero =>
      rw [add_zero,add_zero]
      exact (Enc.step lo hi ht).weaken (Nat.le_add_right m n)
    | @step _ _ z' c' r' lo' hi' ht' =>
      have he : c+16777216*z+(c'+16777216*z')=c+c'+16777216*(z+z') := by omega
      have hf : (c:ℝ)*v 0+r+((c':ℝ)*v 0+r')=((c+c':ℤ):ℝ)*v 0+(r+r') := by
        rw [Int.cast_add];ring
      rw [he,hf]
      exact .step (by omega) (by omega) (ih ht')

theorem Enc.mul (h : Enc v m x a) (k : ℤ) :
    Enc v (k.natAbs*m) (k*x) (k*a) := by
  induction h with
  | zero => rw [mul_zero,mul_zero];exact .zero ..
  | @step v m z c r lo hi ht ih =>
    have hk : ((k*c).natAbs) ≤ k.natAbs*m :=
      (Int.natAbs_mul k c).trans_le (Nat.mul_le_mul_left _ (by omega))
    rw [mul_add,mul_left_comm k (16777216 : ℤ),mul_add,← mul_assoc (k:ℝ),← Int.cast_mul]
    exact .step (by omega) (by omega) ih

/-- A zero relation can be shifted by a full block when the next block
of real weights is a constant multiple of the current block. -/
theorem Enc.pad (k : ℕ) (h : Enc (fun i ↦ v (i+k)) m x a) :
    Enc v m ((16777216 : ℤ)^k*x) a := by
  induction k generalizing v with
  | zero => simpa using h
  | succ k ih =>
    have hh := ih (v := fun i ↦ v (i+1)) (by simpa [Nat.add_right_comm,Nat.add_assoc] using h)
    have he := Enc.step (v := v) (c := 0) (by omega) (by omega) hh
    simpa [pow_succ',mul_assoc] using he

theorem Enc.rescale (h : Enc v m x a) (t : ℝ) :
    Enc (fun i ↦ t*v i) m x (t*a) := by
  induction h with
  | zero => rw [mul_zero];exact .zero ..
  | @step v m z c r lo hi ht ih =>
    rw [mul_add,mul_left_comm t]
    exact Enc.step (v := fun i ↦ t*v i) lo hi ih

def mask : ℕ → ℕ
  | 0 => 0
  | k+1 => 8388608 + 16777216 * mask k

theorem mask_bit (i j : ℕ) (h : j < i) : (mask i).testBit (24*j+23) = true := by
  induction i generalizing j with
  | zero => omega
  | succ i ih =>
    cases j with
    | zero =>
      rw [mask,Nat.testBit_eq_decide_div_mod_eq]
      norm_num
      omega
    | succ j =>
      have he : mask (i+1) >>> 24 = mask i := by
        rw [Nat.shiftRight_eq_div_pow,mask]
        norm_num
        omega
      have ht := ih j (by omega)
      rw [← he,Nat.testBit_shiftRight] at ht
      rwa [show 24*(j+1)+23 = 24+(24*j+23) by omega]

def Good (x : ℤ) : Prop := 0 ≤ x ∧ ∀ i : ℕ, x.toNat.testBit (24*i+23) = false

def good (x : ℤ) : Bool :=
  decide (0 ≤ x) && (x.toNat >>> 1536 == 0) && (x.toNat &&& mask 64 == 0)

theorem good_sound (h : good x = true) : Good x := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  refine ⟨h.1.1,fun i ↦ ?_⟩
  by_cases he : i < 64
  · have hh := congrArg (fun n : ℕ ↦ n.testBit (24*i+23)) h.2
    change (x.toNat &&& mask 64).testBit (24*i+23) = (0:ℕ).testBit (24*i+23) at hh
    rw [Nat.testBit_and,mask_bit _ _ he,Bool.and_true] at hh
    exact hh.trans (by simp)
  · have hh := congrArg (fun n : ℕ ↦ n.testBit (24*i+23-1536)) h.1.2
    change (x.toNat >>> 1536).testBit (24*i+23-1536) = (0:ℕ).testBit (24*i+23-1536) at hh
    rw [Nat.testBit_shiftRight,show 1536+(24*i+23-1536)=24*i+23 by omega] at hh
    exact hh.trans (by simp)

theorem Enc.nonneg (h : Enc v m x a) (hm : m < 8388608) (hv : ∀ i, 0 ≤ v i)
    (hg : Good x) : 0 ≤ a := by
  induction h with
  | zero => exact le_rfl
  | @step v m z c r lo hi ht ih =>
    have hn := hg.1
    have hf := hg.2 0
    rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not] at hf
    norm_num at hf
    have hc : 0 ≤ c := by omega
    have hz : 0 ≤ z := by omega
    have he : (c + 16777216*z).toNat >>> 24 = z.toNat := by
      rw [Nat.shiftRight_eq_div_pow]
      norm_num
      omega
    have hs : Good z := by
      refine ⟨hz,fun i ↦ ?_⟩
      rw [← he,Nat.testBit_shiftRight,show 24+(24*i+23)=24*(i+1)+23 by omega]
      exact hg.2 _
    exact add_nonneg (mul_nonneg (show (0:ℝ) ≤ (c:ℝ) by exact_mod_cast hc) (hv 0))
      (ih hm (fun i ↦ hv (i+1)) hs)

end Letac.Packed
