module

public import LetacRolls.Statistics

@[expose] public section
namespace Letac.Rolls
open Finset

def flipPair (t : Roll × Roll) : Roll × Roll := ((t.1.1,t.2.2),(t.2.1,t.1.2))

theorem crossing (w : Score) (A B : Die) (a : ℝ) (c : Expr) :
    ∑ k ∈ sums A B, w.total (types (cell A B a c) (pairs A B k)) =
    ∑ k ∈ diffs A B, w.exchanged.total (types (cell A B a c) (diagonal A B k)) := by
  let S := A.labels ×ˢ B.labels
  let f := cell A B a c
  let g := fun x : Roll ↦ x.1+x.2
  let h := fun x : Roll ↦ x.1-x.2
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  change 2*(∑ k ∈ S.image g,w.total (types f (Score.part S g k))) =
    2*(∑ k ∈ S.image h,w.exchanged.total (types f (Score.part S h k)))
  rw [Score.aggregate,Score.aggregate]
  congr 1
  have hm (t : Roll × Roll) (ht : t ∈ S ×ˢ S) : flipPair t ∈ S ×ˢ S := by
    simp only [S,flipPair,mem_product] at ht ⊢
    tauto
  refine sum_bij' (fun t _ ↦ flipPair t) (fun t _ ↦ flipPair t) hm hm
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
  rintro ⟨⟨i,j⟩,⟨u,v⟩⟩ _
  simp only [g,h,f,flipPair,ne_eq,Prod.mk.injEq,Score.exchanged,cross_cell]
  split_ifs <;> first | rfl | exfalso;omega

variable {A B : Die} {a : ℝ} {c d p : Expr} {w : Score}
theorem Alphabet.upper (t : Alphabet B a c d) (s : Small A B a)
    {rs : List Row} (valid : Listed A B a c rs) (hc : (compatible rs).scan w.exchanged (cells d) []) :
    ∑ k ∈ sums A B,w.total (types (cell A B a c) (pairs A B k)) ≤ 0 := by
  rw [crossing]
  exact sum_nonpos fun k _ ↦ t.nonpos s valid hc k

theorem in_sums {k : ℤ} (hk : k ∈ sums A B) : (pairs A B k).Nonempty := by
  obtain ⟨t,ht,he⟩ := mem_image.mp hk
  exact ⟨t,mem_filter.mpr ⟨ht,he⟩⟩

theorem valid_sum {i j : ℤ} (hi : i ∈ A.labels) (hj : j ∈ B.labels) :
    i+j ∈ sums A B := mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩

end Letac.Rolls
