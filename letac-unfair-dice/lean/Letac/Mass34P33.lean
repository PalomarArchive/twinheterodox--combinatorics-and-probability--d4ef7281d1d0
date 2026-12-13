module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P140

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p33r1 : List Pick := (choose 12 md (choose 9 mg [((Quad.plus mcb (Quad.plus mae (Quad.opposite mI))),[])]))
def w34p33r3 : List Pick := (choose 26 md (choose 23 mg [((Quad.plus mce (Quad.plus mat (Quad.opposite mI))),[])]))
def w34p33r2 : List Pick := (choose 20 mc (choose 19 md (choose 17 mt [((Quad.plus mag (Quad.opposite mI)),[])])))
def w34p33r5 : List Pick := (choose 38 mt (choose 37 mg (choose 35 mb [((Quad.plus mde (Quad.opposite mI)),[])])))
def w34p33r8 : List Pick := (choose 75 md (choose 74 ma (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])])))

def w34p33rules : Rules := [[18, 148], [74, 150], [76, 150], [38, 70], [38, 74], [18, 40], [52, 70], [18, 52, 74], [52, 76], [34, 38, 52], [24, 70], [24, 46, 74], [24, 76], [24, 38, 46], [40, 46], [74, 148], [40, 74], [18, 24, 38], [18, 24, 46, 52]]

private def w34p33tree : Tree :=
  .split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 1649267542025,.leaf 0,.leaf 0,.leaf 36875676184300974756497372191344773692586280636085538861,.leaf 1099511727203,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 1649267542025,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 1649267542025,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 1649267542025,.leaf 0,.leaf 0,.leaf 4,.leaf 4,.leaf 0,.leaf 0],.leaf 131689281210982922562042377770211586706483,.leaf 1099511727239,.leaf 1099511727239],.split [.leaf 98313,.leaf 6,.leaf 8,.leaf 6,.split [.leaf 98313,.leaf 36779895212996813146709605770456241331265167149718638637,.leaf 0,.leaf 0,.leaf 4,.leaf 4,.leaf 0,.leaf 0],.leaf 6,.leaf 8,.leaf 6],.split [.leaf 98313,.leaf 6,.leaf 8,.leaf 6,.leaf 1649267508323,.leaf 6,.leaf 8,.leaf 6],.leaf 10,.leaf 10,.leaf 10,.leaf 10],.split [.leaf 98313,.split [.leaf 98313,.leaf 12,.leaf 14,.leaf 12,.leaf 16,.leaf 12,.leaf 16,.leaf 12],.split [.leaf 98313,.leaf 6,.leaf 8,.leaf 6,.leaf 16,.leaf 6,.leaf 8,.leaf 6],.leaf 18,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.split [.leaf 98313,.split [.leaf 98313,.leaf 12,.leaf 14,.leaf 12,.leaf 16,.leaf 12,.leaf 16,.leaf 12],.leaf 467854319860978722162148487,.leaf 18,.leaf 10,.leaf 10,.leaf 10,.leaf 10]],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 20,.leaf 22,.leaf 20,.leaf 24,.leaf 20,.leaf 24,.leaf 20],.leaf 26,.leaf 26,.leaf 28,.leaf 28,.leaf 28,.leaf 28],.split [.leaf 98313,.split [.leaf 98313,.leaf 20,.split [.leaf 98313,.leaf 1649267542025,.leaf 30,.leaf 30,.leaf 2,.leaf 2,.leaf 30,.leaf 30],.leaf 20,.leaf 24,.leaf 20,.leaf 24,.leaf 20],.split [.leaf 98313,.leaf 20,.leaf 8,.leaf 20,.leaf 24,.leaf 20,.leaf 24,.leaf 20],.leaf 18,.split [.leaf 98313,.leaf 20,.leaf 32,.leaf 20,.leaf 24,.leaf 20,.leaf 24,.leaf 20],.leaf 65617,.split [.leaf 98313,.leaf 20,.leaf 8,.leaf 20,.leaf 24,.leaf 20,.leaf 24,.leaf 20],.leaf 18],.split [.leaf 98313,.leaf 27670117227255924817,.leaf 26,.leaf 26,.leaf 28,.leaf 28,.leaf 28,.leaf 28]],.split [.leaf 1649267508835,.split [.leaf 98313,.split [.leaf 98313,.leaf 20,.leaf 131008724245303926251557040156429412076643,.leaf 20,.leaf 24,.leaf 20,.leaf 24,.leaf 20],.leaf 467854319860978743636985991,.leaf 34,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.split [.leaf 98313,.split [.leaf 98313,.leaf 20,.leaf 218121015369361031433017719506100243663971,.leaf 20,.leaf 24,.leaf 20,.leaf 24,.leaf 20],.leaf 34,.leaf 34,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 36]]

private theorem w34p33check : Rejected w34p33rules [w34p33r1,w34p33r3,w34p33r2,w34p33r5,w34p33r8] :=
  certify _ _ w34p33tree (by decide +kernel)

theorem w34p33 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p33rules)
    (h1 : f 12 * D.d + (f 9 * D.g + (D.c * (1-D.a) + (D.a * D.e + (-1)))) = 0)
    (h3 : f 26 * D.d + (f 23 * D.g + (D.c * D.e + (D.a * (1-D.c) + (-1)))) = 0)
    (h2 : f 20 * D.c + (f 19 * D.d + (f 17 * (1-D.c) + (D.a * D.g + (-1)))) = 0)
    (h5 : f 38 * (1-D.c) + (f 37 * D.g + (f 35 * (1-D.a) + (D.d * D.e + (-1)))) = 0)
    (h8 : f 75 * D.d + (f 74 * D.a + (f 70 * (1-D.a) + (D.c * D.g + (-1)))) = 0)
    : False := by
  apply w34p33check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice (addChoice ((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) D.rep_md (hf 12)) (by decide) h1
  · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 23)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 17)) D.rep_md (hf 19)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mde.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 35)) D.rep_mg (hf 37)) D.rep_mt (hf 38)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h8

end Letac.Wide
