module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P154

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p98r2 : List Pick := (choose 19 md [((Quad.plus mcb (Quad.plus mag (Quad.opposite mI))),[])])
def w34p98r3 : List Pick := (choose 23 mg [((Quad.plus mde (Quad.plus mat (Quad.opposite mI))),[])])
def w34p98r4 : List Pick := (choose 46 ma (choose 42 mb [((Quad.plus mce (Quad.plus mdg (Quad.opposite mI))),[])]))
def w34p98r1 : List Pick := (choose 13 mc (choose 10 mt (choose 9 mg [((Quad.plus mdb (Quad.plus mae (Quad.opposite mI))),[])])))
def w34p98r5 : List Pick := (choose 53 ma (choose 51 mg (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])])))
def w34p98r6 : List Pick := (choose 75 md (choose 74 ma (choose 71 me (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])]))))

def w34p98rules : Rules := [[38, 84], [18, 38], [20, 92], [38, 98], [38, 102], [26, 140], [26, 142], [38, 46]]

private def w34p98tree : Tree :=
  .split [.leaf 98313,.split [.split [.leaf 27670117777011705883,.leaf 0,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 2,.split [.leaf 98313,.leaf 6,.leaf 8,.leaf 6,.split [.leaf 98313,.leaf 10,.leaf 12,.leaf 10,.leaf 2197961577435612408179351236706463654575173963875,.leaf 10,.leaf 12,.leaf 10,.leaf 405724697647527833834924655013448161776151774029692690582908887581533938390049,.leaf 10,.leaf 12,.leaf 10,.leaf 18446745800286507107,.leaf 10,.leaf 12,.leaf 10],.leaf 6,.leaf 8,.leaf 6],.leaf 2,.leaf 4,.leaf 2],.leaf 0],.leaf 14]]

private theorem w34p98check : Rejected w34p98rules [w34p98r2,w34p98r3,w34p98r4,w34p98r1,w34p98r5,w34p98r6] :=
  certify _ _ w34p98tree (by decide +kernel)

theorem w34p98 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p98rules)
    (h2 : f 19 * D.d + (D.c * (1-D.a) + (D.a * D.g + (-1))) = 0)
    (h3 : f 23 * D.g + (D.d * D.e + (D.a * (1-D.c) + (-1))) = 0)
    (h4 : f 46 * D.a + (f 42 * (1-D.a) + (D.c * D.e + (D.d * D.g + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (f 9 * D.g + (D.d * (1-D.a) + (D.a * D.e + (-1))))) = 0)
    (h5 : f 53 * D.a + (f 51 * D.g + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h6 : f 75 * D.d + (f 74 * D.a + (f 71 * D.e + (f 70 * (1-D.a) + (D.c * D.g + (-1))))) = 0)
    : False := by
  apply w34p98check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 19)) (by decide) h2
  · exact finish (addChoice ((D.rep_mde.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 23)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 42)) D.rep_ma (hf 46)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_mg (hf 51)) D.rep_ma (hf 53)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_me (hf 71)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h6

end Letac.Wide
