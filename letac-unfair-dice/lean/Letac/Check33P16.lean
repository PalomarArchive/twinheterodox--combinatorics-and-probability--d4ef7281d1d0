module

public import Letac.GridAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P168

@[expose] public section
noncomputable section
namespace Letac.Grid
open Packed

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def g33p16r2 : List Pick := [((Quad.plus mce (Quad.plus mat (Quad.opposite mI))),[])]

def g33p16rules : Rules := []

private def g33p16tree : Tree :=
  .split [.leaf 24580]

private theorem g33p16check : Refuted g33p16rules [g33p16r2] :=
  Grid.certified _ _ g33p16tree (by decide +kernel)

theorem g33p16 (D : Vars) (f : ℕ → ℝ) (_hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban f g33p16rules)
    (h2 : D.c * D.e + (D.a * (1-D.c) + (-1)) = 0)
    : False := by
  apply g33p16check D f hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  · exact ((D.rep_mce.add (D.rep_mat.add D.rep_mI.neg)).init (f := f)).finish (by decide) h2

end Letac.Grid
