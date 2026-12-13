module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Place33P3

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p132r3 : List Pick := [((Quad.plus mde (Quad.plus mat (Quad.opposite mI))),[])]
def w34p132r4 : List Pick := [((Quad.plus mcb (Quad.plus mdg (Quad.opposite mI))),[])]
def w34p132r2 : List Pick := (choose 20 mc (choose 17 mt [((Quad.plus mdb (Quad.plus mag (Quad.opposite mI))),[])]))
def w34p132r5 : List Pick := (choose 53 ma (choose 49 mb [((Quad.plus mce (Quad.plus mdt (Quad.opposite mI))),[])]))

def w34p132rules : Rules := [[34, 106]]

private def w34p132tree : Tree :=
  .split [.split [.split [.leaf 98313,.split [.leaf 98313,.leaf 309485028628378796251253787,.leaf 0,.leaf 0],.leaf 309485037851750815926160155,.leaf 65635]]]

private theorem w34p132check : Rejected w34p132rules [w34p132r3,w34p132r4,w34p132r2,w34p132r5] :=
  certify _ _ w34p132tree (by decide +kernel)

theorem w34p132 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p132rules)
    (h3 : D.d * D.e + (D.a * (1-D.c) + (-1)) = 0)
    (h4 : D.c * (1-D.a) + (D.d * D.g + (-1)) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (D.d * (1-D.a) + (D.a * D.g + (-1)))) = 0)
    (h5 : f 53 * D.a + (f 49 * (1-D.a) + (D.c * D.e + (D.d * (1-D.c) + (-1)))) = 0)
    : False := by
  apply w34p132check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mde.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) (by decide) h3
  · exact finish ((D.rep_mcb.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) (by decide) h4
  · exact finish (addChoice (addChoice ((D.rep_mdb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_ma (hf 53)) (by decide) h5

end Letac.Wide
