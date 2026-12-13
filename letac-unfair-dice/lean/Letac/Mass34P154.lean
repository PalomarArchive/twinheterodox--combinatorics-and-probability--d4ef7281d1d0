module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P158

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p154r5 : List Pick := (choose 43 me [((Quad.plus mcb (Quad.plus mdg (Quad.opposite mI))),[])])
def w34p154r2 : List Pick := (choose 20 mc (choose 17 mt [((Quad.plus mde (Quad.plus mag (Quad.opposite mI))),[])]))
def w34p154r3 : List Pick := (choose 26 md (choose 22 me [((Quad.plus mcg (Quad.plus mat (Quad.opposite mI))),[])]))
def w34p154r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt [((Quad.plus mae (Quad.opposite mI)),[])])))
def w34p154r7 : List Pick := (choose 68 md (choose 67 ma (choose 63 mb [((Quad.plus mce (Quad.opposite mI)),[])])))

def w34p154rules : Rules := [[44, 52], [24, 44], [26, 44], [34, 52], [40, 44], [20, 24, 52], [52, 86], [53, 134], [86, 136], [40, 86]]

private def w34p154tree : Tree :=
  .split [.split [.split [.leaf 98313,.leaf 18446745740156962861,.leaf 18446745740156962843,.leaf 0],.split [.leaf 98313,.split [.leaf 98313,.leaf 131349006612224712390376726982237184166993,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2],.leaf 6,.leaf 6],.split [.leaf 98313,.leaf 8,.split [.leaf 98313,.leaf 131349001419927849019845892049722977455131,.leaf 27670117227255925841,.leaf 10,.leaf 7788445758074404296092483403746635,.leaf 65581,.leaf 1099511729215,.leaf 10],.leaf 8],.leaf 65671],.split [.split [.leaf 98313,.leaf 1099511727149,.leaf 12,.leaf 0],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 1649267541001,.leaf 14,.leaf 14,.leaf 16,.leaf 16,.leaf 14,.leaf 14],.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2],.leaf 6,.leaf 6],.leaf 18,.leaf 18]]

private theorem w34p154check : Rejected w34p154rules [w34p154r5,w34p154r2,w34p154r3,w34p154r1,w34p154r7] :=
  certify _ _ w34p154tree (by decide +kernel)

theorem w34p154 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p154rules)
    (h5 : f 43 * D.e + (D.c * (1-D.a) + (D.d * D.g + (-1))) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (D.d * D.e + (D.a * D.g + (-1)))) = 0)
    (h3 : f 26 * D.d + (f 22 * D.e + (D.c * D.g + (D.a * (1-D.c) + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (D.a * D.e + (-1)))) = 0)
    (h7 : f 68 * D.d + (f 67 * D.a + (f 63 * (1-D.a) + (D.c * D.e + (-1)))) = 0)
    : False := by
  apply w34p154check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 43)) (by decide) h5
  · exact finish (addChoice (addChoice ((D.rep_mde.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mcg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 22)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_ma (hf 67)) D.rep_md (hf 68)) (by decide) h7

end Letac.Wide
