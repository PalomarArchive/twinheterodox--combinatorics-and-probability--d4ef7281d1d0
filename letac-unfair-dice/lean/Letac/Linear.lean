module

public import Letac.Packed

@[expose] public section
noncomputable section
namespace Letac.Packed

structure Basis (w : ℕ) where
  v : ℕ → ℝ
  nn : ∀ i, 0 ≤ v i
  positive : ∀ i, i % w = 0 ∨ i % w = w-1 → 0 < v i
  ratio : ℝ
  next : ∀ i, v (i+w) = ratio * v i

variable {w : ℕ} (s : Basis w)

def Zero (z : ℤ) : Prop := Enc s.v 256 z 0

theorem Basis.iterate (k i : ℕ) : s.v (i+k*w) = s.ratio^k * s.v i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul,← Nat.add_assoc,s.next,ih,pow_succ',mul_assoc]

theorem Zero.lift {x : ℤ} (h : Zero s x) (j : ℕ) :
    Zero s ((16777216 : ℤ)^(j*w)*x) := by
  apply Enc.pad
  have he := Enc.rescale h (s.ratio^j)
  simpa only [mul_zero,← Basis.iterate] using he

theorem digit (i : ℕ) : Enc s.v 1 ((16777216 : ℤ)^i) (s.v i) := by
  have h : Enc (fun j ↦ s.v (j+i)) 1 1 (s.v i) := by
    have he := Enc.step (v := fun j ↦ s.v (j+i)) (c := 1) (m := 1)
      (by decide) (by decide) (Enc.zero ..)
    simpa using he
  simpa only [mul_one] using Enc.pad (v := s.v) i h

def Holds (xs : List ℤ) : Prop := ∀ x ∈ xs, Zero s x

def lookup (xs : List ℤ) (i : ℕ) : ℤ := xs[i]?.getD 0

theorem Holds.lookup_zero {xs : List ℤ} (h : Holds s xs) (i : ℕ) : Zero s (lookup xs i) := by
  unfold lookup
  cases he : xs[i]? with
  | none => exact Enc.zero ..
  | some a => exact h a (List.mem_of_getElem? he)

-- Each 24-bit word specifies a signed coefficient, a shift, and an equation.
def coeff (x : ℕ) : ℤ :=
  if x % 256 < 128 then Int.ofNat (x / 256 % 65536) else -Int.ofNat (x / 256 % 65536)

def combine (w : ℕ) (xs : List ℤ) : ℕ → ℕ → ℤ × ℕ
  | 0, _ => (0,0)
  | n+1, x =>
    if x == 0 then (0,0) else
    let z := combine w xs n (x / 16777216)
    let e := lookup xs (x % 16)
    let j := x / 16 % 8
    (coeff x * ((16777216 : ℤ)^(j*w) * e) + z.1, (x / 256 % 65536) + z.2)

theorem combine_sound {xs : List ℤ} (h : Holds s xs) (n x : ℕ) :
    Enc s.v ((combine w xs n x).2 * 256) (combine w xs n x).1 0 := by
  induction n generalizing x with
  | zero => exact Enc.zero ..
  | succ n ih =>
    rw [combine]
    split
    · exact Enc.zero ..
    · have he := Enc.mul (Zero.lift s (h.lookup_zero s (x % 16)) (x / 16 % 8)) (coeff x)
      have hc : (coeff x).natAbs = x / 256 % 65536 := by
        by_cases hp : x % 256 < 128
        · exact congrArg Int.natAbs (show coeff x = Int.ofNat (x/256%65536) by simp only [coeff,hp,ite_true])
        · simp only [coeff,hp,ite_false,Int.natAbs_neg];rfl
      have hh := he.add (ih (x/16777216))
      rw [hc,mul_zero,zero_add,← Nat.add_mul] at hh
      exact hh

def check (w : ℕ) (xs : List ℤ) (key : ℕ) : Bool :=
  let i := key % 64
  let z := combine w xs 64 (key / 64)
  (i % w == 0 || i % w == w-1) && (decide (z.2 < 32768)) &&
    good (z.1 - (16777216 : ℤ)^i)

theorem check_sound {xs : List ℤ} {key : ℕ} (h : Holds s xs) (he : check w xs key = true) :
    False := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at he
  have hx := combine_sound s h 64 (key / 64)
  have hd := (digit s (key % 64)).mul (-1)
  have hh := hx.add hd
  rw [neg_one_mul,← sub_eq_add_neg,Int.cast_neg,Int.cast_one,neg_one_mul,zero_add] at hh
  have hn := hh.nonneg (by have := he.1.2;norm_num;omega) s.nn (good_sound he.2)
  exact (s.positive _ he.1.1).not_ge (neg_nonneg.mp hn)

end Letac.Packed
