module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P102

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p156r5 : List Pick := [((Quad.plus mcb (Quad.plus mdg (Quad.opposite mI))),[])]
def w34p156r3 : List Pick := (choose 26 md [((Quad.plus mat (Quad.opposite mI)),[])])
def w34p156r2 : List Pick := (choose 20 mc (choose 17 mt [((Quad.plus mde (Quad.plus mag (Quad.opposite mI))),[])]))
def w34p156r6 : List Pick := (choose 53 ma (choose 49 mb [((Quad.plus mce (Quad.plus mdt (Quad.opposite mI))),[])]))
def w34p156r1 : List Pick := (choose 13 mc (choose 10 mt (choose 9 mg [((Quad.plus mae (Quad.opposite mI)),[])])))

def w34p156rules : Rules := [[26, 52, 98], [34, 52], [40, 98], [18, 106], [20, 106]]

private def w34p156tree : Tree :=
  .split [.split [.leaf 98313,.split [.split [.leaf 98313,.split [.leaf 98313,.leaf 87112293821617896787865040799634229923957,.leaf 7788445603331899745708477576744987,.leaf 87112291245752033075533627245505443631215,.leaf 0,.leaf 2934421517540321776461024246291409817004424007797,.leaf 0,.leaf 65653],.leaf 1099511727131,.leaf 18446745740156963867],.leaf 2,.split [.leaf 98313,.leaf 4,.split [.leaf 98313,.leaf 6,.leaf 8,.leaf 6,.leaf 392005294603061793460442015608298587394129,.leaf 6,.leaf 8,.leaf 6],.leaf 4],.leaf 2]]]

private theorem w34p156check : Rejected w34p156rules [w34p156r5,w34p156r3,w34p156r2,w34p156r6,w34p156r1] :=
  certify _ _ w34p156tree (by decide +kernel)

theorem w34p156 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p156rules)
    (h5 : D.c * (1-D.a) + (D.d * D.g + (-1)) = 0)
    (h3 : f 26 * D.d + (D.a * (1-D.c) + (-1)) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (D.d * D.e + (D.a * D.g + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 49 * (1-D.a) + (D.c * D.e + (D.d * (1-D.c) + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1)))) = 0)
    : False := by
  apply w34p156check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mcb.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) (by decide) h5
  · exact finish (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mde.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1

end Letac.Wide
