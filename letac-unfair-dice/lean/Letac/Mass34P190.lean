module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Place33P11

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p190r3 : List Pick := [((Quad.plus mce (Quad.plus mdg (Quad.plus mat (Quad.opposite mI)))),[])]
def w34p190r4 : List Pick := [((Quad.plus mcb (Quad.plus mde (Quad.opposite mI))),[])]
def w34p190r2 : List Pick := (choose 20 mc (choose 17 mt [((Quad.plus mdb (Quad.plus mag (Quad.opposite mI))),[])]))
def w34p190r6 : List Pick := (choose 74 ma (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])]))
def w34p190r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt [((Quad.plus mae (Quad.opposite mI)),[])])))

def w34p190rules : Rules := [[24, 41], [26, 140], [34, 148], [40, 140], [25, 40], [20, 148]]

private def w34p190tree : Tree :=
  .split [.split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 3665172162321501830872982939470479003150159253531,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 4,.leaf 4],.split [.leaf 98313,.leaf 6,.split [.leaf 8,.leaf 8,.leaf 2203670524990578244892983530654123199766259110499,.leaf 10,.leaf 8,.leaf 8,.leaf 1099511729179,.leaf 10],.leaf 6],.leaf 65635]]]

private theorem w34p190check : Rejected w34p190rules [w34p190r3,w34p190r4,w34p190r2,w34p190r6,w34p190r1] :=
  certify _ _ w34p190tree (by decide +kernel)

theorem w34p190 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p190rules)
    (h3 : D.c * D.e + (D.d * D.g + (D.a * (1-D.c) + (-1))) = 0)
    (h4 : D.c * (1-D.a) + (D.d * D.e + (-1)) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (D.d * (1-D.a) + (D.a * D.g + (-1)))) = 0)
    (h6 : f 74 * D.a + (f 70 * (1-D.a) + (D.c * D.g + (-1))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (D.a * D.e + (-1)))) = 0)
    : False := by
  apply w34p190check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mce.add (D.rep_mdg.add (D.rep_mat.add D.rep_mI.neg))).init (f := literal f)) (by decide) h3
  · exact finish ((D.rep_mcb.add (D.rep_mde.add D.rep_mI.neg)).init (f := literal f)) (by decide) h4
  · exact finish (addChoice (addChoice ((D.rep_mdb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_ma (hf 74)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1

end Letac.Wide
