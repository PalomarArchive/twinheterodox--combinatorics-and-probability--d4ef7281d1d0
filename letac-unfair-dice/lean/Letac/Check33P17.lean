module

public import Letac.GridAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Place24P12

@[expose] public section
noncomputable section
namespace Letac.Grid
open Packed

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def g33p17r1 : List Pick := [((Quad.plus mcb (Quad.plus mae (Quad.opposite mI))),[])]

def g33p17rules : Rules := []

private def g33p17tree : Tree :=
  .split [.leaf 24580]

private theorem g33p17check : Refuted g33p17rules [g33p17r1] :=
  Grid.certified _ _ g33p17tree (by decide +kernel)

theorem g33p17 (D : Vars) (f : ℕ → ℝ) (_hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban f g33p17rules)
    (h1 : D.c * (1-D.a) + (D.a * D.e + (-1)) = 0)
    : False := by
  apply g33p17check D f hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  · exact ((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := f)).finish (by decide) h1

end Letac.Grid
