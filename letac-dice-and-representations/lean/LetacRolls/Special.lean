module

public import LetacRolls.Parseval
public import LetacRolls.Dispatch

@[expose] public section
noncomputable section
namespace Letac.Rolls.Exceptional
open Finset Polynomial

def U (A : Die) (i : ℤ) : ℚ := if i ∈ A.light then 0 else 1
def F (A : Die) (i : ℤ) : ℚ := if i ∈ A.light then 1 else 0

def G (i : ℕ) : ℚ := if i=1 then 1 else 0
def D (i : ℕ) : ℚ := if i=2 then 1 else if i=3 then -1 else 0
def P (i : ℕ) : ℚ := if i=0 then 1 else if i=2 then -1 else if i=3 then 2 else 0

def onB (B : Die) (a : ℝ) (v : ℕ → ℚ) (j : ℤ) := v (col B a specialC j)

def rule (v w : ℕ → ℚ) (i : ℕ) := if i < 4 then v i else -w (i-4)

def rows := sumRows specialC specialD specialP

def obey (v w : ℕ → ℚ) := rows.all (fun r ↦ decide ((r.map (rule v w)).sum = 0))

theorem laws : obey D G = true ∧ obey G P = true := by decide +kernel

def cost : Score := scoreOf (fun i ↦ if i=5 then -1 else 0)
  (fun i j ↦ if i=1 ∧ (j=4 ∨ j=7) then 1 else 0)

def bonus (i : ℕ) : ℤ := if i=1 then 1 else if i=5 then -1 else 0

theorem certificate : (compatible rows).scan cost.exchanged (cells specialD) [] = true ∧
    rows.all (fun r ↦ decide ((r.map bonus).sum ≤ cost.total r)) = true := by decide +kernel

variable {A B : Die} {a : ℝ}

theorem rule_at (v w : ℕ → ℚ) (i j : ℤ) :
    rule v w (cell A B a specialC (i,j)) =
      U A i * onB B a v j - F A i * onB B a w j := by
  have h := col_lt B a specialC j
  by_cases hl : i ∈ A.light
  · simp [cell,hl,rule,show ¬4+col B a specialC j<4 by omega,U,F,onB]
  simp [cell,hl,rule,h,U,F,onB]

theorem from_rows (_s : Small A B a) (_t : Alphabet B a specialC specialD) (h : Listed A B a specialC Exceptional.rows)
    {v w : ℕ → ℚ} (he : obey v w = true) :
    mask A (U A) * mask B (onB B a v) = mask A (F A) * mask B (onB B a w) := by
  ext n
  let k := (n:ℤ)+(base A+base B)
  have hk : base A+base B ≤ k := by unfold k;omega
  have hn : (k-(base A+base B)).toNat = n := by unfold k;omega
  rw [← hn,convolution _ _ _ _ hk,convolution _ _ _ _ hk,← sub_eq_zero,← sum_sub_distrib]
  by_cases hr : (pairs A B k).Nonempty
  · have hz := of_decide_eq_true (List.all_eq_true.mp he _ (h hr))
    rw [sum_types] at hz
    rw [← hz]
    refine sum_congr rfl ?_
    rintro ⟨i,j⟩ _
    exact (rule_at _ _ _ _).symm
  simp [not_nonempty_iff_eq_empty.mp hr]

theorem value_one (A : Die) (f : ℤ → ℚ) : (mask A f).eval 1 = ∑ i ∈ A.labels, f i := by
  simp [mask,Encoding.encode,eval_finsetSum]

end Letac.Rolls.Exceptional
