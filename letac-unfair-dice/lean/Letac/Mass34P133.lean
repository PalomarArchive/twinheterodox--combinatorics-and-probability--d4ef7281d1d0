module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P98

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p133r3 : List Pick := [((Quad.plus mde (Quad.plus mat (Quad.opposite mI))),[])]
def w34p133r6 : List Pick := (choose 61 md [((Quad.plus mcb (Quad.opposite mI)),[])])
def w34p133r2 : List Pick := (choose 20 mc (choose 17 mt [((Quad.plus mdb (Quad.plus mag (Quad.opposite mI))),[])]))
def w34p133r4 : List Pick := (choose 46 ma (choose 42 mb [((Quad.plus mce (Quad.plus mdg (Quad.opposite mI))),[])]))
def w34p133r5 : List Pick := (choose 53 ma (choose 50 me (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])])))
def w34p133r7 : List Pick := (choose 74 ma (choose 71 me (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])])))

def w34p133rules : Rules := [[98, 122], [85, 100], [34, 106], [84, 122], [34, 92], [40, 84], [40, 140], [40, 142]]

private def w34p133tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.split [.split [.leaf 98313,.leaf 0,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2],.leaf 6,.leaf 8,.leaf 8],.split [.leaf 1649267508251,.leaf 10,.split [.leaf 98313,.leaf 0,.leaf 2,.leaf 2,.split [.leaf 98313,.leaf 12,.leaf 14,.leaf 12,.leaf 217780725376254089250081759642513947333677,.leaf 12,.leaf 14,.leaf 12],.leaf 0,.leaf 2,.leaf 2],.leaf 10],.leaf 65635]]]

private theorem w34p133check : Rejected w34p133rules [w34p133r3,w34p133r6,w34p133r2,w34p133r4,w34p133r5,w34p133r7] :=
  certify _ _ w34p133tree (by decide +kernel)

theorem w34p133 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p133rules)
    (h3 : D.d * D.e + (D.a * (1-D.c) + (-1)) = 0)
    (h6 : f 61 * D.d + (D.c * (1-D.a) + (-1)) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (D.d * (1-D.a) + (D.a * D.g + (-1)))) = 0)
    (h4 : f 46 * D.a + (f 42 * (1-D.a) + (D.c * D.e + (D.d * D.g + (-1)))) = 0)
    (h5 : f 53 * D.a + (f 50 * D.e + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h7 : f 74 * D.a + (f 71 * D.e + (f 70 * (1-D.a) + (D.c * D.g + (-1)))) = 0)
    : False := by
  apply w34p133check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mde.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) (by decide) h3
  · exact finish (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_md (hf 61)) (by decide) h6
  · exact finish (addChoice (addChoice ((D.rep_mdb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 42)) D.rep_ma (hf 46)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_ma (hf 53)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_me (hf 71)) D.rep_ma (hf 74)) (by decide) h7

end Letac.Wide
