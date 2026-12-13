module

public import Letac.GridAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Place33P12

@[expose] public section
noncomputable section
namespace Letac.Grid
open Packed

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def g24p11r2 : List Pick := [((Quad.plus mcd (Quad.plus mae (Quad.opposite mI))),[])]
def g24p11r3 : List Pick := (append 19 md [((Quad.plus mce (Quad.plus mat (Quad.opposite mI))),[])])

def g24p11rules : Rules := []

private def g24p11tree : Tree :=
  .split [.split [.leaf 24580,.leaf 77975719994844281099575556]]

private theorem g24p11check : Refuted g24p11rules [g24p11r2,g24p11r3] :=
  Grid.certified _ _ g24p11tree (by decide +kernel)

theorem g24p11 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban f g24p11rules)
    (h2 : D.c * D.d + (D.a * D.e + (-1)) = 0)
    (h3 : f 19 * D.d + (D.c * D.e + (D.a * (1-D.c) + (-1))) = 0)
    : False := by
  apply g24p11check D f hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact ((D.rep_mcd.add (D.rep_mae.add D.rep_mI.neg)).init (f := f)).finish (by decide) h2
  · exact (((D.rep_mce.add (D.rep_mat.add D.rep_mI.neg)).init (f := f)).step D.rep_md (hf 19)).finish (by decide) h3

end Letac.Grid
