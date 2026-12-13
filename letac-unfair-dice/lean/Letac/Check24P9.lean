module

public import Letac.GridAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Place33P16

@[expose] public section
noncomputable section
namespace Letac.Grid
open Packed

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def g24p9r2 : List Pick := [((Quad.plus mcb (Quad.plus mae (Quad.opposite mI))),[])]

def g24p9rules : Rules := []

private def g24p9tree : Tree :=
  .split [.leaf 24580]

private theorem g24p9check : Refuted g24p9rules [g24p9r2] :=
  Grid.certified _ _ g24p9tree (by decide +kernel)

theorem g24p9 (D : Vars) (f : ℕ → ℝ) (_hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban f g24p9rules)
    (h2 : D.c * (1-D.a) + (D.a * D.e + (-1)) = 0)
    : False := by
  apply g24p9check D f hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  · exact ((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := f)).finish (by decide) h2

end Letac.Grid
