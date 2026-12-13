module

public import LetacRolls.Force

@[expose] public section
namespace Letac.Rolls
open Finset Expr

def separate (p w : Expr) := !divides p w && !divides p (w.minus unit) && !divides p (w.minus comp)

def distinct (c d p : Expr) :=
  separate p c && (d == zero || (separate p d && !divides p (d.minus c)))

def coversAll (d : Expr) (rows : List Row) :=
  (cells d).all (fun i ↦ rows.any (fun r ↦ r.contains i))

variable {A B : Die} {a : ℝ} {p c d : Expr}

theorem Law.separates (h : Law a p) (e : uniform A B) {w : Expr}
    (hv : atReal a w ∈ B.values) (hn : atReal a w ≠ 1-a) : separate p w = true := by
  have ⟨hp,hl⟩ := e.swap.values_range hv
  simp [separate,Bool.eq_false_iff, h.test,sub_eq_zero,hp.ne',hl.ne,hn]

theorem Alphabet.distinct (t : Alphabet B a c d) (s : Small A B a) (h : Law a p) :
    Rolls.distinct c d p = true := by
  rw [Rolls.distinct,h.separates s.eq t.newC t.neC,Bool.true_and]
  by_cases hz : d=zero
  · simp [hz]
  obtain ⟨hm,hn,he⟩ := t.newD hz
  simp [h.separates s.eq hm hn,Bool.eq_false_iff,h.test,sub_eq_zero,he]

theorem Alphabet.covered (t : Alphabet B a c d) (s : Small A B a) {rs : List Row} (valid : Listed A B a c rs) :
    coversAll d rs = true := by
  rw [coversAll,List.all_eq_true]
  intro u hu
  obtain ⟨i,hi,j,hj,he⟩ := t.all_cells s hu
  have hp : (i,j) ∈ pairs A B (i+j) := mem_pairs.mpr ⟨hi,hj,rfl⟩
  exact List.any_eq_true.mpr ⟨_,valid (show (pairs A B (i+j)).Nonempty from ⟨_,hp⟩),
    List.contains_iff_mem.mpr (mem_types.mpr ⟨_,hp,he⟩)⟩

end Letac.Rolls
