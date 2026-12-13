module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P181

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p148r2 : List Pick := [((Quad.plus mcb (Quad.plus mde (Quad.plus mag (Quad.opposite mI)))),[])]
def w34p148r3 : List Pick := (choose 26 md (choose 22 me [((Quad.plus mcg (Quad.plus mat (Quad.opposite mI))),[])]))
def w34p148r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt [((Quad.plus mae (Quad.opposite mI)),[])])))
def w34p148r5 : List Pick := (choose 45 mt (choose 43 me (choose 42 mb [((Quad.plus mdg (Quad.opposite mI)),[])])))
def w34p148r7 : List Pick := (choose 68 md (choose 67 ma (choose 63 mb [((Quad.plus mce (Quad.opposite mI)),[])])))

def w34p148rules : Rules := [[44, 85], [53, 134], [86, 136], [24, 44], [26, 44], [45, 84], [52, 86], [52, 90], [24, 86], [20, 24, 52], [26, 86], [44, 52]]

private def w34p148tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 0,.split [.leaf 98313,.leaf 1649267542025,.leaf 2,.leaf 2,.leaf 36875676184300974756497372191344773692586280636085538933,.leaf 1099511727167,.leaf 2,.leaf 2],.leaf 0,.split [.leaf 98313,.leaf 1649267542025,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2],.leaf 0,.leaf 621885060099687083027976065863736387853687268458725460171459707,.leaf 0,.leaf 1099511727239],.leaf 6,.leaf 6,.leaf 8,.leaf 8,.leaf 6,.leaf 6],.split [.leaf 98313,.split [.leaf 98313,.leaf 10,.leaf 12,.leaf 10,.leaf 14,.leaf 10,.leaf 12,.leaf 10],.split [.leaf 98313,.leaf 10,.leaf 16,.leaf 10,.leaf 14,.leaf 10,.leaf 16,.leaf 10],.leaf 18,.split [.leaf 98313,.leaf 10,.leaf 20,.leaf 10,.leaf 14,.leaf 10,.leaf 20,.leaf 10],.leaf 65581,.split [.leaf 98313,.leaf 10,.leaf 16,.leaf 10,.leaf 14,.leaf 10,.leaf 16,.leaf 10],.leaf 18],.leaf 22]]

private theorem w34p148check : Rejected w34p148rules [w34p148r2,w34p148r3,w34p148r1,w34p148r5,w34p148r7] :=
  certify _ _ w34p148tree (by decide +kernel)

theorem w34p148 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p148rules)
    (h2 : D.c * (1-D.a) + (D.d * D.e + (D.a * D.g + (-1))) = 0)
    (h3 : f 26 * D.d + (f 22 * D.e + (D.c * D.g + (D.a * (1-D.c) + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (D.a * D.e + (-1)))) = 0)
    (h5 : f 45 * (1-D.c) + (f 43 * D.e + (f 42 * (1-D.a) + (D.d * D.g + (-1)))) = 0)
    (h7 : f 68 * D.d + (f 67 * D.a + (f 63 * (1-D.a) + (D.c * D.e + (-1)))) = 0)
    : False := by
  apply w34p148check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mcb.add (D.rep_mde.add (D.rep_mag.add D.rep_mI.neg))).init (f := literal f)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mcg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 22)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 42)) D.rep_me (hf 43)) D.rep_mt (hf 45)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_ma (hf 67)) D.rep_md (hf 68)) (by decide) h7

end Letac.Wide
