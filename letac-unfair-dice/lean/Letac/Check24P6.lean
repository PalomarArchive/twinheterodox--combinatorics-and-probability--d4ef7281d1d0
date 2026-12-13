module

public import Letac.GridAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Place33P17

@[expose] public section
noncomputable section
namespace Letac.Grid
open Packed

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def g24p6r2 : List Pick := [((Quad.plus mcd (Quad.plus mae (Quad.opposite mI))),[])]
def g24p6r1 : List Pick := (append 8 me [((Quad.plus mcb (Quad.plus mad (Quad.opposite mI))),[])])

def g24p6rules : Rules := []

private def g24p6tree : Tree :=
  .split [.split [.leaf 24580,.leaf 77975719994844281099575556]]

private theorem g24p6check : Refuted g24p6rules [g24p6r2,g24p6r1] :=
  Grid.certified _ _ g24p6tree (by decide +kernel)

theorem g24p6 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban f g24p6rules)
    (h2 : D.c * D.d + (D.a * D.e + (-1)) = 0)
    (h1 : f 8 * D.e + (D.c * (1-D.a) + (D.a * D.d + (-1))) = 0)
    : False := by
  apply g24p6check D f hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact ((D.rep_mcd.add (D.rep_mae.add D.rep_mI.neg)).init (f := f)).finish (by decide) h2
  · exact (((D.rep_mcb.add (D.rep_mad.add D.rep_mI.neg)).init (f := f)).step D.rep_me (hf 8)).finish (by decide) h1

end Letac.Grid
