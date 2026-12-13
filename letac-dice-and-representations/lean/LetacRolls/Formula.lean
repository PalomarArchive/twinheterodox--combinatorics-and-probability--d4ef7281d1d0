module

public import LetacRolls.Discovery

@[expose] public section
namespace Letac.Rolls

/-- Low-to-high integer coefficients. Only shift the first four positions. -/
structure Expr where
  k : ℤ
  l : ℤ
  m : ℤ
  n : ℤ
  o : ℤ
deriving DecidableEq, Repr

namespace Expr
def zero : Expr := ⟨0,0,0,0,0⟩
def unit : Expr := ⟨1,0,0,0,0⟩
def var : Expr := ⟨0,1,0,0,0⟩
def comp : Expr := ⟨1,-1,0,0,0⟩
def times (p : Expr) : Expr := ⟨0,p.k,p.l,p.m,p.n⟩
def plus (p q : Expr) : Expr := ⟨p.k+q.k,p.l+q.l,p.m+q.m,p.n+q.n,p.o+q.o⟩
def minus (p q : Expr) : Expr := ⟨p.k-q.k,p.l-q.l,p.m-q.m,p.n-q.n,p.o-q.o⟩
def rest (p q : Expr) := (unit.minus p).minus q

noncomputable def atReal (a : ℝ) (p : Expr) :=
  (p.k:ℝ) + p.l*a + p.m*a^2 + p.n*a^3 + p.o*a^4

variable (a : ℝ) (p q : Expr)
@[simp] theorem unit_at : atReal a unit = 1 := by simp [unit,atReal]
@[simp] theorem var_at : atReal a var = a := by simp [var,atReal]
@[simp] theorem zero_at : atReal a zero = 0 := by simp [zero,atReal]
@[simp] theorem comp_at : atReal a comp = 1-a := by simp [comp,atReal,sub_eq_add_neg]
@[simp] theorem plus_at : atReal a (p.plus q) = atReal a p + atReal a q := by
  simp only [plus,atReal,Int.cast_add];ring
@[simp] theorem minus_at : atReal a (p.minus q) = atReal a p - atReal a q := by
  simp only [minus,atReal,Int.cast_sub];ring
@[simp] theorem rest_at : atReal a (rest p q) = 1-atReal a p-atReal a q := by simp [rest]
theorem times_at (hp : p.o = 0) : atReal a p.times = a*atReal a p := by
  simp only [times,atReal,hp,Int.cast_zero];ring

def initial := [zero,var,comp]
def prior := [zero,var,comp,comp.times]
def later (c : Expr) := [zero,var,comp,comp.times,c,c.times]
def options (s t : List Expr) := s.flatMap (fun p ↦ t.map (rest p))

def allowed (a : ℝ) (s : List Expr) (x : ℝ) := ∃ p ∈ s, atReal a p = x

theorem options_mem {s t : List Expr} {x u v : ℝ}
    (hu : allowed a s u) (hv : allowed a t v) (he : x = 1-u-v) :
    allowed a (options s t) x := by
  obtain ⟨p,hp,rfl⟩ := hu
  obtain ⟨q,hq,rfl⟩ := hv
  exact ⟨rest p q,List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩,
    (rest_at a p q).trans he.symm⟩

theorem small (hp : p ∈ options prior initial) : p.o=0 ∧ p.n=0 := by
  revert p
  decide

theorem less (hp : p ∈ options prior initial) (hq : q ∈ options (later p) (later p)) :
    q.o = 0 := by
  have hp' := small p hp
  obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp hq
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  simp [later] at hu hv
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [rest,minus,times,unit,zero,var,comp,hp'.1,hp'.2]

end Expr
end Letac.Rolls
