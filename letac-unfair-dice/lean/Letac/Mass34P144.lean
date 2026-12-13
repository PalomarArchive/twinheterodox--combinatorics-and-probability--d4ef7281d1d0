module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Place33P4

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p144r4 : List Pick := [((Quad.plus mcb (Quad.plus mde (Quad.opposite mI))),[])]
def w34p144r2 : List Pick := (choose 20 mc (choose 17 mt [((Quad.plus mdb (Quad.plus mag (Quad.opposite mI))),[])]))
def w34p144r5 : List Pick := (choose 46 ma (choose 42 mb [((Quad.plus mce (Quad.plus mdg (Quad.opposite mI))),[])]))
def w34p144r3 : List Pick := (choose 26 md (choose 23 mg (choose 22 me [((Quad.plus mat (Quad.opposite mI)),[])])))
def w34p144r6 : List Pick := (choose 53 ma (choose 50 me (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])])))
def w34p144r7 : List Pick := (choose 74 ma (choose 71 me (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])])))
def w34p144r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt (choose 9 mg [((Quad.plus mae (Quad.opposite mI)),[])]))))

def w34p144rules : Rules := [[24, 41], [26, 98], [85, 142], [34, 106], [46, 148], [34, 52], [84, 143], [44, 92], [46, 92], [40, 84], [40, 52, 98], [40, 100]]

private def w34p144tree : Tree :=
  .split [.split [.leaf 98313,.split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 10406540032191318903507506611532368065341769248895941508432001939642963,.leaf 7788445761701191626826775598831697,.leaf 1461501772082725755993621731475610421653592414287,.leaf 0,.leaf 0,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 4,.leaf 4,.leaf 1649267541001,.leaf 1099511729233,.leaf 4,.leaf 4],.leaf 24711492063673218993168439202914597827666971413262209045,.leaf 1099511730221,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.split [.leaf 98313,.split [.leaf 98313,.leaf 621885072359650702039971715131006507408943843419030457650615323,.leaf 4,.leaf 4,.leaf 8,.leaf 8,.leaf 4,.leaf 4],.split [.leaf 98313,.leaf 11650386270751003319351321096769265554750061848813201872537964891930573345854107711392997108773983404476337260501666403355,.leaf 4,.leaf 4,.leaf 8,.leaf 8,.leaf 4,.leaf 4],.leaf 1099511730221,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 1099511727221,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 12,.leaf 12,.leaf 5184674891616145089161797599240559665716170863695495611462790479780838714588907442599146344872024819315370929973417383011,.leaf 18446745267710628981,.leaf 12,.leaf 12,.leaf 18446745757336835409,.leaf 65653],.leaf 36767651876977741294908272842482513075922319430207482513333561186741519855662248368182963224613073017344099,.leaf 1099511730221,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 130668436787498020111167839236440564337691,.split [.leaf 98313,.split [.leaf 12,.leaf 12,.leaf 1649267509323,.leaf 18446745267710628981,.leaf 12,.leaf 12,.leaf 8,.leaf 8],.split [.leaf 12,.leaf 12,.leaf 1649267509323,.leaf 1099511731317,.leaf 12,.leaf 12,.leaf 8,.leaf 8],.leaf 1099511730221,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 10,.leaf 10,.leaf 10,.leaf 10],.split [.leaf 98313,.leaf 14,.leaf 16,.leaf 14,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 65671],.split [.leaf 1649267508251,.leaf 18,.split [.leaf 98313,.leaf 14,.leaf 16,.leaf 14,.split [.leaf 98313,.leaf 20,.leaf 22,.leaf 22,.leaf 27670117227255926811,.leaf 20,.leaf 22,.leaf 22],.leaf 14,.leaf 16,.leaf 14],.leaf 18],.leaf 1099511727203]]

private theorem w34p144check : Rejected w34p144rules [w34p144r4,w34p144r2,w34p144r5,w34p144r3,w34p144r6,w34p144r7,w34p144r1] :=
  certify _ _ w34p144tree (by decide +kernel)

theorem w34p144 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p144rules)
    (h4 : D.c * (1-D.a) + (D.d * D.e + (-1)) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (D.d * (1-D.a) + (D.a * D.g + (-1)))) = 0)
    (h5 : f 46 * D.a + (f 42 * (1-D.a) + (D.c * D.e + (D.d * D.g + (-1)))) = 0)
    (h3 : f 26 * D.d + (f 23 * D.g + (f 22 * D.e + (D.a * (1-D.c) + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 50 * D.e + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h7 : f 74 * D.a + (f 71 * D.e + (f 70 * (1-D.a) + (D.c * D.g + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1))))) = 0)
    : False := by
  apply w34p144check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mcb.add (D.rep_mde.add D.rep_mI.neg)).init (f := literal f)) (by decide) h4
  · exact finish (addChoice (addChoice ((D.rep_mdb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 42)) D.rep_ma (hf 46)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 22)) D.rep_mg (hf 23)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_me (hf 71)) D.rep_ma (hf 74)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1

end Letac.Wide
