module

public import LetacRolls.TableSign
public import LetacRolls.Catalog

@[expose] public section
noncomputable section
namespace Letac.Rolls
open Expr

namespace Tables

/-- Pad a one-term row with zero. Both summands can be chosen freely. -/
def next (L known : List Expr) :=
  ((options L L).filter fun q ↦ decide (q ∉ zero :: unit :: known)).dedup

def drawings : List (Expr × Expr) :=
  (next prior [comp]).flatMap fun c ↦ (next (later c) [comp,c]).map fun d ↦ (c,d)

/-- At most three terms, listed in nondecreasing order of their positions
in the alphabet. Each tail includes its first element, so repeats are allowed. -/
def residuals (c d : Expr) : List Expr :=
  [zero,comp,c,d,var,comp.times,c.times,d.times].tails.flatMap fun
    | [] => []
    | x::xs => (x::xs).tails.flatMap fun
      | [] => []
      | y::ys => (y::ys).map fun z ↦ (rest x y).minus z

def swapCD (x : Palette) : Palette := (x.1,x.2.2,x.2.1)

/-- A monic integer cubic with independent powers, a negative discriminant
and a real root between zero and one. One nonzero residual must vanish
there. The two displayed quadratic representatives have the proposed values. -/
def ordered (x : Palette) : Prop :=
  ∃ c d g a, (c,d) ∈ drawings ∧ g ∈ residuals c d ∧ g ≠ zero ∧ atReal a g = 0 ∧
    free a ∧ disc (cubic x.1) < 0 ∧ atReal a (cubic x.1) = 0 ∧ 0 < a ∧ a < 1 ∧
    atReal a c ∈ Set.Ioo (0:ℝ) 1 ∧ atReal a d ∈ Set.Ioo (0:ℝ) 1 ∧
    atReal a c ≠ 1-a ∧ atReal a d ≠ 1-a ∧ atReal a c ≠ atReal a d ∧
    atReal a (quadratic x.2.1) = atReal a c ∧ atReal a (quadratic x.2.2) = atReal a d

def admissible (x : Palette) := ordered x ∨ ordered (swapCD x)

def coeffs (q : Expr) : Triple := (q.k,q.l,q.m)

def reduced (p q : Expr) := coeffs (q.minus (p.factor q))

def table (p c d : Expr) : Palette := (coeffs p,reduced p c,reduced p d)

def valid (p c d : Expr) :=
  let u := quadratic (reduced p c)
  let v := quadratic (reduced p d)
  decide (u ≠ comp ∧ v ≠ comp ∧ u ≠ v) && inside p u && inside p v

def extracted (g : Expr) : List Expr :=
  if g=zero then [] else (rawFactors g).filter (fun p ↦ good p && divides p g)

def generate (c d : Expr) : List Palette :=
  (((residuals c d).flatMap extracted).filter (fun p ↦ valid p c d)).map (fun p ↦ table p c d)

def computed := drawings.flatMap (fun z ↦ generate z.1 z.2)

theorem drawing_counts : (next prior [comp]).length = 7 ∧ drawings.length = 106 := by
  decide +kernel

end Tables
end Letac.Rolls
