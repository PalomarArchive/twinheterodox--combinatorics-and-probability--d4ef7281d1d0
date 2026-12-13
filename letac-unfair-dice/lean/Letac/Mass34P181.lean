module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P160

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p181r4 : List Pick := [((Quad.plus mcb (Quad.plus mdg (Quad.opposite mI))),[])]
def w34p181r1 : List Pick := (choose 13 mc (choose 10 mt [((Quad.plus mdb (Quad.plus mae (Quad.opposite mI))),[])]))
def w34p181r2 : List Pick := (choose 20 mc (choose 17 mt [((Quad.plus mde (Quad.plus mag (Quad.opposite mI))),[])]))
def w34p181r3 : List Pick := (choose 26 md (choose 22 me [((Quad.plus mcg (Quad.plus mat (Quad.opposite mI))),[])]))
def w34p181r6 : List Pick := (choose 67 ma (choose 63 mb [((Quad.plus mce (Quad.opposite mI)),[])]))
def w34p181r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL [((Quad.plus mabL (Quad.opposite mIL)),[])])))

def w34p181rules : Rules := [[20, 52], [44, 127], [10, 41], [12, 44], [53, 134], [40, 44], [26, 44], [34, 52]]

private def w34p181tree : Tree :=
  .split [.split [.leaf 98313,.split [.split [.leaf 98313,.leaf 18446745740156963885,.leaf 0,.leaf 0],.split [.leaf 98313,.split [.leaf 2,.split [.leaf 98311,.leaf 305573604437230886204593930517038275925111,.leaf 4,.leaf 4,.leaf 6,.leaf 6,.leaf 4,.leaf 4],.leaf 2,.leaf 8],.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 10,.leaf 0,.leaf 0],.leaf 65671],.split [.split [.leaf 5115255819471865849653239621013802699722800073773,.leaf 12,.leaf 18446745740156963867,.leaf 12],.split [.leaf 98313,.leaf 12,.leaf 14,.leaf 12],.split [.leaf 98313,.leaf 12,.leaf 5212579738410642152251723656301595,.leaf 12],.leaf 65671],.leaf 1099511727167]]

private theorem w34p181check : Rejected w34p181rules [w34p181r4,w34p181r1,w34p181r2,w34p181r3,w34p181r6,w34p181r0] :=
  certify _ _ w34p181tree (by decide +kernel)

theorem w34p181 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p181rules)
    (h4 : D.c * (1-D.a) + (D.d * D.g + (-1)) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (D.d * (1-D.a) + (D.a * D.e + (-1)))) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (D.d * D.e + (D.a * D.g + (-1)))) = 0)
    (h3 : f 26 * D.d + (f 22 * D.e + (D.c * D.g + (D.a * (1-D.c) + (-1)))) = 0)
    (h6 : f 67 * D.a + (f 63 * (1-D.a) + (D.c * D.e + (-1))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (D.a * (1-D.a) + (-1)))) = 0)
    : False := by
  apply w34p181check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mcb.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) (by decide) h4
  · exact finish (addChoice (addChoice ((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice ((D.rep_mde.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mcg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 22)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_ma (hf 67)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0

end Letac.Wide
