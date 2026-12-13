module

public import LetacRolls.Proper

@[expose] public section
namespace Letac.Rolls
open Expr

/-- If a quartic vanishes modulo a monic cubic, recover the cubic
from the linear cofactor with guessed constant coefficient z. -/
def recover (q : Expr) (z : ℤ) : Expr :=
  let m := (q.n-z)/q.o
  let l := (q.m-z*m)/q.o
  let k := (q.l-z*l)/q.o
  ⟨k,l,m,1,0⟩

def guesses (n : ℕ) := (List.range (n+1)).flatMap (fun i : ℕ ↦ [(i:ℤ),-(i:ℤ)])

def rawFactors (q : Expr) :=
  if q.o = 0 then [⟨q.k/q.n,q.l/q.n,q.m/q.n,1,0⟩]
  else ⟨q.k/q.o,q.l/q.o,q.m/q.o,q.n/q.o,1⟩ :: (guesses q.k.natAbs).map (recover q)

def factors (q : Expr) :=
  (rawFactors q).filter (fun p ↦ proper p && divides p q)

variable {p q : Expr} {a : ℝ}

theorem guess_mem {z u k : ℤ} (he : k=z*u) (hu : u ≠ 0) : z ∈ guesses k.natAbs := by
  apply List.mem_flatMap.mpr
  refine ⟨z.natAbs,List.mem_range.mpr ?_,by simpa using Int.natAbs_eq z⟩
  rw [he,Int.natAbs_mul]
  exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hu))

theorem recovery {z : ℤ} (hn : q.o ≠ 0) (he : q.n=q.o*p.m+z)
    (hm : q.m=q.o*p.l+z*p.m) (hl : q.l=q.o*p.k+z*p.l)
    (hp : p.n=1) (ho : p.o=0) : recover q z = p := by
  have m : (q.n-z)/q.o = p.m := by rw [he,add_sub_cancel_right,Int.mul_ediv_cancel_left _ hn]
  have l : (q.m-z*p.m)/q.o = p.l := by rw [hm,add_sub_cancel_right,Int.mul_ediv_cancel_left _ hn]
  have k : (q.l-z*p.l)/q.o = p.k := by rw [hl,add_sub_cancel_right,Int.mul_ediv_cancel_left _ hn]
  simp only [recover,m,l,k,← hp,← ho]

theorem Law.factor_mem (h : Law a p) (he : atReal a q = 0) (h₀ : q ≠ zero) : p ∈ factors q := by
  have hf := h.test.mpr he
  refine List.mem_filter.mpr ⟨?_,by rw [h.proper,hf];rfl⟩
  have eq := of_decide_eq_true hf
  change q = p.factor q at eq
  by_cases hz : q.o=0
  · have hn : q.n ≠ 0 := fun e ↦ h₀ (h.unique he hz (fun _ ↦ e))
    have ho : p.o=0 := by
      by_contra h'
      exact h₀ (h.unique he hz (fun e ↦ (h' e).elim))
    have hp := (h.shape.resolve_right (by simp [ho])).2
    have heq : q = p.scale q.n := by
      simpa [factor,ho,hz,plus,scale,times] using eq
    have hk := congrArg Expr.k heq
    have hl := congrArg Expr.l heq
    have hm := congrArg Expr.m heq
    simp only [scale] at hk hl hm
    simp only [rawFactors,hz,ite_true,List.mem_singleton,hk,hl,hm,
      Int.mul_ediv_cancel_left _ hn,← hp,← ho]
  rw [rawFactors,ite_eq_right hz,List.mem_cons]
  rcases h.shape with hs|hs
  · right
    let z := q.n-q.o*p.m
    have heq : q = (p.times.scale q.o).plus (p.scale z) := by rw [factor,ite_eq_left hs.1] at eq;exact eq
    have hk := congrArg Expr.k heq
    have hl := congrArg Expr.l heq
    have hm := congrArg Expr.m heq
    simp only [times,scale,plus,mul_zero,zero_add] at hk hl hm
    exact List.mem_map.mpr ⟨z,guess_mem hk h.nonzero,
      recovery hz (by unfold z;ring) hm hl hs.2 hs.1⟩
  left
  have heq : q = p.scale q.o := by simpa only [factor,hs.1,one_ne_zero,ite_false] using eq
  have hk := congrArg Expr.k heq
  have hl := congrArg Expr.l heq
  have hm := congrArg Expr.m heq
  have hn := congrArg Expr.n heq
  simp only [scale] at hk hl hm hn
  simp only [hk,hl,hm,hn,Int.mul_ediv_cancel_left _ hz,← hs.1]

end Letac.Rolls
