module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P115

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p163r2 : List Pick := (choose 19 md [((Quad.plus mce (Quad.plus mag (Quad.opposite mI))),[])])
def w34p163r5 : List Pick := (choose 37 mg [((Quad.plus mcb (Quad.plus mde (Quad.opposite mI))),[])])
def w34p163r3 : List Pick := (choose 26 md (choose 22 me [((Quad.plus mcg (Quad.plus mat (Quad.opposite mI))),[])]))
def w34p163r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt [((Quad.plus mae (Quad.opposite mI)),[])])))
def w34p163r6 : List Pick := (choose 45 mt (choose 43 me (choose 42 mb [((Quad.plus mdg (Quad.opposite mI)),[])])))

def w34p163rules : Rules := [[45, 84], [24, 86], [75, 90], [20, 24, 52], [52, 74], [24, 38, 44], [26, 44], [26, 86], [38, 74]]

private def w34p163tree : Tree :=
  .split [.split [.split [.leaf 98313,.leaf 311902879979377141578172425,.split [.leaf 98313,.leaf 464227533466993736575716379,.split [.leaf 98313,.leaf 0,.leaf 2,.leaf 0,.leaf 4,.leaf 0,.leaf 4,.leaf 0],.leaf 6,.leaf 5232861993271798207432767437900829,.leaf 1099511729161,.leaf 5253144396830820707725974777793563,.leaf 6],.leaf 310693954087705438056450695],.split [.leaf 98313,.leaf 311902879979377141578172425,.leaf 8,.leaf 8]],.split [.split [.leaf 98313,.split [.leaf 98313,.leaf 27670117227255924853,.leaf 27814232982267432035,.leaf 10,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.split [.leaf 98313,.leaf 27670117227255924835,.leaf 27814232982267432035,.leaf 6,.split [.leaf 98313,.leaf 0,.leaf 14,.leaf 0,.leaf 4,.leaf 0,.leaf 4,.leaf 0],.leaf 1099511728431,.leaf 1099511728155,.leaf 6],.leaf 1099511728167],.leaf 16]]

private theorem w34p163check : Rejected w34p163rules [w34p163r2,w34p163r5,w34p163r3,w34p163r1,w34p163r6] :=
  certify _ _ w34p163tree (by decide +kernel)

theorem w34p163 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p163rules)
    (h2 : f 19 * D.d + (D.c * D.e + (D.a * D.g + (-1))) = 0)
    (h5 : f 37 * D.g + (D.c * (1-D.a) + (D.d * D.e + (-1))) = 0)
    (h3 : f 26 * D.d + (f 22 * D.e + (D.c * D.g + (D.a * (1-D.c) + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (D.a * D.e + (-1)))) = 0)
    (h6 : f 45 * (1-D.c) + (f 43 * D.e + (f 42 * (1-D.a) + (D.d * D.g + (-1)))) = 0)
    : False := by
  apply w34p163check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mce.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 19)) (by decide) h2
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mde.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 37)) (by decide) h5
  · exact finish (addChoice (addChoice ((D.rep_mcg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 22)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 42)) D.rep_me (hf 43)) D.rep_mt (hf 45)) (by decide) h6

end Letac.Wide
