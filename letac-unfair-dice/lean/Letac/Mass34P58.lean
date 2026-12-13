module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P41

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p58r2 : List Pick := (choose 19 md (choose 15 me [((Quad.plus mcb (Quad.plus mag (Quad.opposite mI))),[])]))
def w34p58r3 : List Pick := (choose 26 md (choose 22 me [((Quad.plus mcg (Quad.plus mat (Quad.opposite mI))),[])]))
def w34p58r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt [((Quad.plus mae (Quad.opposite mI)),[])])))
def w34p58r6 : List Pick := (choose 45 mt (choose 43 me (choose 42 mb [((Quad.plus mdg (Quad.opposite mI)),[])])))
def w34p58r8 : List Pick := (choose 68 md (choose 67 ma (choose 63 mb [((Quad.plus mce (Quad.opposite mI)),[])])))

def w34p58rules : Rules := [[30, 134], [86, 136], [90, 136], [24, 84], [24, 86], [26, 30], [52, 84], [30, 52, 86], [52, 90], [20, 24, 52], [38, 84], [38, 44, 86], [38, 90], [24, 38, 44], [26, 44], [86, 134], [26, 84], [26, 86], [24, 30, 38], [30, 38, 44, 52]]

private def w34p58tree : Tree :=
  .split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 1649267542025,.leaf 0,.leaf 0,.leaf 36875676184300974756497372191344773692586280636085538897,.leaf 1099511727167,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 1649267542025,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 1649267542025,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 1649267542025,.leaf 0,.leaf 0,.leaf 4,.leaf 4,.leaf 0,.leaf 0],.leaf 131689281210982922562042377770211586706519,.leaf 1099511727239,.leaf 1099511727239],.split [.leaf 98313,.leaf 6,.leaf 8,.leaf 6,.split [.leaf 98313,.leaf 36779895212996813146709605770456241331265167149718638673,.leaf 0,.leaf 0,.leaf 4,.leaf 4,.leaf 0,.leaf 0],.leaf 6,.leaf 8,.leaf 6],.split [.leaf 98313,.leaf 6,.leaf 8,.leaf 6,.leaf 1649267508287,.leaf 6,.leaf 8,.leaf 6],.leaf 10,.leaf 10,.leaf 10,.leaf 10],.split [.leaf 98313,.split [.leaf 98313,.leaf 12,.leaf 14,.leaf 12,.leaf 16,.leaf 12,.leaf 16,.leaf 12],.split [.leaf 98313,.leaf 6,.leaf 8,.leaf 6,.leaf 16,.leaf 6,.leaf 8,.leaf 6],.leaf 18,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.split [.leaf 98313,.split [.leaf 98313,.leaf 12,.leaf 14,.leaf 12,.leaf 16,.leaf 12,.leaf 16,.leaf 12],.leaf 467854319860978722162148487,.leaf 18,.leaf 10,.leaf 10,.leaf 10,.leaf 10]],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 20,.leaf 22,.leaf 20,.leaf 24,.leaf 20,.leaf 24,.leaf 20],.leaf 26,.leaf 26,.leaf 28,.leaf 28,.leaf 28,.leaf 28],.split [.leaf 98313,.split [.leaf 98313,.leaf 20,.split [.leaf 98313,.leaf 1649267542025,.leaf 30,.leaf 30,.leaf 2,.leaf 2,.leaf 30,.leaf 30],.leaf 20,.leaf 24,.leaf 20,.leaf 24,.leaf 20],.split [.leaf 98313,.leaf 6,.leaf 8,.leaf 6,.leaf 24,.leaf 6,.leaf 8,.leaf 6],.leaf 18,.split [.leaf 98313,.leaf 32,.leaf 34,.leaf 32,.leaf 24,.leaf 32,.leaf 34,.leaf 32],.leaf 65581,.split [.leaf 98313,.leaf 6,.leaf 8,.leaf 6,.leaf 24,.leaf 6,.leaf 8,.leaf 6],.leaf 18],.split [.leaf 98313,.leaf 27670117227255924781,.leaf 26,.leaf 18,.leaf 28,.leaf 28,.leaf 28,.leaf 28]],.split [.leaf 1649267508799,.split [.leaf 98313,.split [.leaf 98313,.leaf 20,.leaf 131008724245303926251557040156429412076607,.leaf 20,.leaf 24,.leaf 20,.leaf 24,.leaf 20],.leaf 467854319860978743636985991,.leaf 36,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.split [.leaf 98313,.split [.leaf 98313,.leaf 20,.leaf 218121015369361031433017719506100243663935,.leaf 20,.leaf 24,.leaf 20,.leaf 24,.leaf 20],.leaf 36,.leaf 18,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 38]]

private theorem w34p58check : Rejected w34p58rules [w34p58r2,w34p58r3,w34p58r1,w34p58r6,w34p58r8] :=
  certify _ _ w34p58tree (by decide +kernel)

theorem w34p58 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p58rules)
    (h2 : f 19 * D.d + (f 15 * D.e + (D.c * (1-D.a) + (D.a * D.g + (-1)))) = 0)
    (h3 : f 26 * D.d + (f 22 * D.e + (D.c * D.g + (D.a * (1-D.c) + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (D.a * D.e + (-1)))) = 0)
    (h6 : f 45 * (1-D.c) + (f 43 * D.e + (f 42 * (1-D.a) + (D.d * D.g + (-1)))) = 0)
    (h8 : f 68 * D.d + (f 67 * D.a + (f 63 * (1-D.a) + (D.c * D.e + (-1)))) = 0)
    : False := by
  apply w34p58check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice (addChoice ((D.rep_mcb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 15)) D.rep_md (hf 19)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mcg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 22)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 42)) D.rep_me (hf 43)) D.rep_mt (hf 45)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_ma (hf 67)) D.rep_md (hf 68)) (by decide) h8

end Letac.Wide
