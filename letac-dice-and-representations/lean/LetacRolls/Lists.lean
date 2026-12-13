module

public import LetacRolls.Witness

@[expose] public section
namespace Letac.Rolls
open Finset Expr

abbrev Row := List ℕ
abbrev Roll := ℤ × ℤ

noncomputable def types (f : Roll → ℕ) (S : Finset Roll) : Row :=
  (S.toList.map f).mergeSort (fun x y ↦ decide (x ≤ y))

theorem types_perm (f : Roll → ℕ) (S : Finset Roll) :
    List.Perm (types f S) (S.toList.map f) := List.mergeSort_perm _ _

theorem mem_types {f : Roll → ℕ} {S : Finset Roll} {i : ℕ} :
    i ∈ types f S ↔ ∃ p ∈ S, f p=i := by
  rw [(types_perm f S).mem_iff]
  simp only [List.mem_map,mem_toList]

theorem sum_types {M : Type} [AddCommMonoid M] (g : ℕ → M) (f : Roll → ℕ) (S : Finset Roll) :
    ((types f S).map g).sum = ∑ p ∈ S, g (f p) := by
  rw [((types_perm f S).map _).sum_eq,List.map_map,sum_map_toList]
  rfl

def tailRows (s : List ℕ) (i : ℕ) :=
  (s.filter (fun j ↦ decide (i ≤ j))).flatMap fun j ↦
    [i,j] :: (s.filter (fun k ↦ decide (j ≤ k))).map (fun k ↦ [i,j,k])

def short (s : List ℕ) : List Row := s.flatMap fun i ↦ [i] :: tailRows s i

theorem mem_short {s r : List ℕ} (hn : r ≠ []) (hl : r.length ≤ 3)
    (hs : r.Pairwise (· ≤ ·)) (hm : ∀ i ∈ r, i ∈ s) : r ∈ short s := by
  match r with
  | [] => contradiction
  | i::l =>
    refine List.mem_flatMap.mpr ⟨i,hm _ (by simp),?_⟩
    match l with
    | [] => simp
    | j::t =>
      have h := (List.pairwise_cons.mp hs).1 j (by simp)
      apply List.mem_cons_of_mem
      refine List.mem_flatMap.mpr ⟨j,List.mem_filter.mpr ⟨hm _ (by simp),decide_eq_true h⟩,?_⟩
      match t with
      | [] => simp
      | k::u =>
        have hu : u=[] := by simp only [List.length_cons] at hl;exact List.length_eq_zero_iff.mp (by omega)
        have g := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 k (by simp)
        apply List.mem_cons_of_mem
        refine List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨hm _ (by simp),decide_eq_true g⟩,?_⟩
        rw [hu]

def expression (c d : Expr) : Row → Expr
  | [] => zero
  | i::r => (entry c d i).plus (expression c d r)

def residual (c d : Expr) (r : Row) := unit.minus (expression c d r)

theorem expression_at (a : ℝ) (c d : Expr) (r : Row) :
    atReal a (expression c d r) = (r.map (fun i ↦ atReal a (entry c d i))).sum := by
  induction r with
  | nil => simp [expression]
  | cons i r ih => simp [expression,ih]

variable {A B : Die} {a : ℝ} {c d p : Expr} {k : ℤ}

def standard (r : Row) := if r.contains 0 then decide (r=[0]) else decide (2 ≤ r.length)

theorem regular (s : Small A B a) (c : Expr) (hn : (pairs A B k).Nonempty) :
    standard (types (cell A B a c) (pairs A B k)) = true := by
  have hl := (types_perm (cell A B a c) (pairs A B k)).length_eq
  rw [List.length_map,length_toList] at hl
  rw [standard]
  split
  · rename_i he
    obtain ⟨⟨i,j⟩,hp,hc⟩ := mem_types.mp (List.contains_iff_mem.mp he)
    have hm : i ∉ A.light ∧ j ∉ B.light := by
      simp only [cell,col] at hc
      split_ifs at hc <;> simp_all
    rw [s.eq.unique hp hm.1 hm.2,decide_eq_true_eq]
    have ht := types_perm (cell A B a c) {(i,j)}
    simpa [hc] using ht
  rename_i he
  rw [decide_eq_true_eq,hl]
  by_contra! h
  have hh := card_pos.mpr hn
  obtain ⟨⟨i,j⟩,hp⟩ := card_eq_one.mp (show (pairs A B k).card=1 by omega)
  obtain ⟨hi,hj⟩ := s.eq.maximal hp
  exact he (List.contains_iff_mem.mpr (mem_types.mpr
    ⟨(i,j),by simp [hp],by simp [cell,col,hi,hj]⟩))

def sumRows (c d p : Expr) :=
  (short (cells d)).filter (fun r ↦ standard r && divides p (residual c d r))

def Listed (A B : Die) (a : ℝ) (c : Expr) (rs : List Row) :=
  ∀ {k : ℤ}, (pairs A B k).Nonempty → types (cell A B a c) (pairs A B k) ∈ rs

theorem Alphabet.valid (t : Alphabet B a c d) (s : Small A B a) (h : Law a p)
    (bound : tight A B) : Listed A B a c (sumRows c d p) := by
  intro k hn
  have hp := types_perm (cell A B a c) (pairs A B k)
  apply List.mem_filter.mpr
  constructor
  · refine mem_short ?_ ?_ (List.pairwise_mergeSort' _ _) ?_
    · intro hz
      have hl := hp.length_eq
      rw [hz,List.length_nil,List.length_map,length_toList] at hl
      exact hn.ne_empty (card_eq_zero.mp hl.symm)
    · rw [hp.length_eq,List.length_map,length_toList]
      exact bound _
    intro i hi
    obtain ⟨⟨u,v⟩,hu,rfl⟩ := mem_types.mp hi
    exact (t.entry_at s (mem_pairs.mp hu).1 (mem_pairs.mp hu).2.1).1
  rw [regular s c hn,Bool.true_and,h.test, residual,minus_at,unit_at,expression_at,sum_types,sub_eq_zero,← s.eq.normalized hn]
  refine sum_congr rfl ?_
  rintro ⟨u,v⟩ hu
  exact (t.entry_at s (mem_pairs.mp hu).1 (mem_pairs.mp hu).2.1).2.symm

end Letac.Rolls
