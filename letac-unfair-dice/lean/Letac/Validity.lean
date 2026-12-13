module

public import Letac.Moments

@[expose] public section
noncomputable section
namespace Letac.Packed

variable {n l i : ℕ} {S : List ℕ} (D : Data n)

def selection (D : Data n) (l : ℕ) : Prop :=
  (l = n ∧ 2 * D.a = 1) ∨ (l < n ∧ D.d l = D.a)

theorem Dword (hn : n ≤ 5) (hs : S ∈ choices n) :
    Enc D.basis.v 25 (sub S) (D.weight S) := by
  have h := List.mem_sublists.mp (List.mem_filter.mp hs).1
  have hl : S.length ≤ 5 := h.length_le.trans (by simpa)
  exact (D.subset S (fun j hj ↦ List.mem_range.mp (h.subset hj))).weaken
    ((Nat.mul_le_mul hl hn).trans (by decide))

theorem Dunit (hn : n ≤ 5) : Enc D.basis.v 6 (initialSum n) 1 := by
  have h := D.initial (i := n) le_rfl
  rw [D.last] at h
  exact h.weaken (by omega)

theorem Data.start_ok (hn : n ≤ 5) (hl : selection D l) : Zero D.basis (start n l) := by
  have hu := Dunit D hn
  unfold start
  rcases hl with ⟨rfl,ha⟩|⟨hl,hv⟩
  · simp only [ite_true]
    apply D.cert hu (hu.mul (-2)) (by decide)
    norm_num
    linarith [D.pivot,congrArg ((1+D.t)* ·) ha]
  · simp only [hl.ne,ite_false]
    have he := hu.mul (-1)
    rw [neg_one_mul] at he
    apply D.cert (D.initial hl.le) he (by norm_num;omega)
    rw [hv]
    norm_num
    linarith [D.pivot]

theorem Data.lower_ok (hn : n ≤ 5) (hl : selection D l) (hs : S ∈ choices n)
    (h : D.a*(1-D.a)+D.weight S = 1) : Zero D.basis (lower n l S) := by
  have hu := Dunit D hn
  have hw := Dword D hn hs
  unfold lower
  rcases hl with ⟨rfl,ha⟩|⟨hl,hv⟩
  · simp only [ite_true]
    apply D.cert ((hw.mul 4).sub (hu.mul 3)) (Enc.zero _ 0) (by decide)
    norm_num
    have he : 4 * D.weight S - 3 = 0 := by nlinarith [congrArg (D.a * ·) ha]
    exact Or.inr he
  · simp only [hl.ne,ite_false]
    apply D.cert (hw.sub hu) (hu.sub (D.initial hl.le)) (by omega)
    rw [hv]
    linarith [congrArg ((1+D.t) * ·) h,congrArg (· * (1-D.a)) D.pivot]

theorem Data.interior_ok (hn : n ≤ 5) (hl : selection D l) (hi : i<n)
    (hs : S ∈ choices n) (h : D.a*D.d i+D.weight S = 1) :
    Zero D.basis (interior n l i S) := by
  have hu := Dunit D hn
  have hw := Dword D hn hs
  have hp := (D.initial hi.le).weaken (show i+1 ≤ 6 by omega)
  unfold interior
  rcases hl with ⟨rfl,ha⟩|⟨hl,_⟩
  · simp only [ite_true]
    apply D.cert (((hw.mul 2).add hp).sub (hu.mul 2)) (Enc.zero _ 0) (by decide)
    have he : 2 * D.weight S + D.d i - 2 = 0 := by linarith [congrArg (· * D.d i) ha]
    norm_num
    exact Or.inr he
  · simp only [hl.ne,ite_false]
    apply D.cert (hw.sub hu) hp (by decide)
    linarith [congrArg ((1+D.t) * ·) h,congrArg (· * D.d i) D.pivot]

theorem Data.shared_ok (hn : n ≤ 5) (hl : l < n) (hv : D.d l = D.a)
    (hs : S ∈ choices n) (h : D.weight S = D.a ∨ D.weight S + (1-D.a) = D.a) :
    ∃ b, Zero D.basis (shared n l S b) := by
  have hu := Dunit D hn
  have hw := Dword D hn hs
  have hp := (D.initial hl.le).weaken (show l+1 ≤ 6 by omega)
  rcases h with h|h
  · refine ⟨false,?_⟩
    apply D.cert (hw.sub hp) (Enc.zero _ 0) (by decide)
    rw [h,hv,sub_self,mul_zero,mul_zero,add_zero]
  · refine ⟨true,?_⟩
    apply D.cert ((hw.add hu).sub (hp.mul 2)) (Enc.zero _ 0) (by decide)
    norm_num
    exact Or.inr (by linarith)

end Letac.Packed
