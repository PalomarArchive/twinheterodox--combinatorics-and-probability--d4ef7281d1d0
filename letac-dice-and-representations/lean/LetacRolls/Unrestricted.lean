module

public import LetacRolls.Fill
public import LetacRolls.Certificate

@[expose] public section
namespace Letac.Rolls
open Finset Expr

def unrestricted (b : Grading) (c d p : Expr) :=
  (fill (b.cost p c d) b.unitCost b.unitCost (cells d)).filter
    (fun r ↦ divides p (residual c d r))

variable {A B : Die} {a : ℝ} {p c d : Expr} {b : Grading}

theorem Alphabet.arbitrary (t : Alphabet B a c d) (s : Small A B a) (h : Law a p)
    (hb : b.positive p c d = true) : Listed A B a c (unrestricted b c d p) := by
  intro k hn
  let r := types (cell A B a c) (pairs A B k)
  have hm (i) (hi : i ∈ r) : i ∈ cells d := by
    obtain ⟨⟨u,v⟩,hu,rfl⟩ := mem_types.mp hi
    exact (t.entry_at s (mem_pairs.mp hu).1 (mem_pairs.mp hu).2.1).1
  have hd : divides p (residual c d r) = true := by
    rw [h.test,residual,minus_at,unit_at,expression_at,sum_types,sub_eq_zero,← s.eq.normalized hn]
    refine sum_congr rfl ?_
    rintro ⟨u,v⟩ hu
    exact (t.entry_at s (mem_pairs.mp hu).1 (mem_pairs.mp hu).2.1).2.symm
  refine List.mem_filter.mpr ⟨fill_complete _ _ _ _ _ le_rfl ?_ hm
    (List.pairwise_mergeSort' _ _) (b.balance p hb r hm hd),hd⟩
  intro i hi
  have hi' : 0 < b.weight p (entry c d i) := of_decide_eq_true (List.all_eq_true.mp hb i hi)
  unfold Grading.cost
  omega

def productCount (i : ℕ) : ℕ := if 5 ≤ i then 1 else 0
def newCount (i : ℕ) : ℕ := if 2 ≤ i%4 then 1 else 0

theorem product_count (i j : ℤ) : productCount (cell A B a c (i,j)) =
    if i ∈ A.light ∧ j ∈ B.light then 1 else 0 := by
  simp only [productCount,cell,col]
  split_ifs <;> first | rfl | omega | tauto

theorem new_count (i j : ℤ) : newCount (cell A B a c (i,j)) =
    if j ∈ B.light ∧ B.weight j ≠ 1-a then 1 else 0 := by
  simp only [newCount,cell,col]
  split_ifs <;> first | rfl | omega | tauto

def initialTest (rs : List Row) :=
  rs.any (fun r ↦ r.contains 5 && decide ((r.map productCount).sum = 1)) &&
    rs.any (fun r ↦ decide ((r.map productCount).sum ≤ 1 ∧ (r.map newCount).sum=1) &&
      (decide ((r.map productCount).sum = 0) || r.contains 5))

theorem Small.first_products (s : Small A B a) (c : Expr) {y : ℤ} (hy : y ≤ s.second) :
    ((types (cell A B a c) (pairs A B (base A+y))).map productCount).sum =
      if y=s.second then 1 else 0 := by
  rw [sum_types]
  by_cases he : y=s.second
  · subst y
    rw [sum_eq_single_of_mem _ s.at_second]
    · simp [product_count,s.lightA,s.lightB]
    rintro ⟨i,j⟩ hm hn
    rw [product_count,ite_eq_right (fun hl ↦ hn (s.only_first le_rfl hm hl.1 hl.2))]
  rw [ite_eq_right he]
  apply sum_eq_zero
  rintro ⟨i,j⟩ hm
  rw [product_count]
  apply ite_eq_right
  intro hh
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (s.only_first hy hm hh.1 hh.2)
  have eq := (mem_pairs.mp hm).2.2
  apply he
  unfold Small.second
  omega

end Letac.Rolls
