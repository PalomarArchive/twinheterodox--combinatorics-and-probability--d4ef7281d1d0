module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P189

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p152r3 : List Pick := [((Quad.plus mdg (Quad.plus mat (Quad.opposite mI))),[])]
def w34p152r2 : List Pick := (choose 20 mc (choose 17 mt [((Quad.plus mde (Quad.plus mag (Quad.opposite mI))),[])]))
def w34p152r5 : List Pick := (choose 53 ma (choose 49 mb [((Quad.plus mce (Quad.plus mdt (Quad.opposite mI))),[])]))
def w34p152r1 : List Pick := (choose 13 mc (choose 10 mt (choose 9 mg [((Quad.plus mae (Quad.opposite mI)),[])])))
def w34p152r4 : List Pick := (choose 34 mc (choose 31 mt (choose 30 mg [((Quad.plus mdb (Quad.opposite mI)),[])])))
def w34p152r6 : List Pick := (choose 61 md (choose 58 mg (choose 57 me [((Quad.plus mcb (Quad.opposite mI)),[])])))
def w34p152r7 : List Pick := (choose 75 md (choose 74 ma (choose 71 me (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])]))))

def w34p152rules : Rules := [[18, 35], [20, 122], [20, 148], [107, 150], [68, 98], [26, 114], [98, 122], [19, 34], [34, 122], [34, 106], [20, 40, 60], [40, 114], [40, 116], [20, 106]]

private def w34p152tree : Tree :=
  .split [.split [.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.split [.leaf 98313,.split [.leaf 98313,.leaf 130668436909192483777707176026090714010645,.leaf 37067238086946231911882323019846623276258445266419553305,.leaf 18446745740156964909,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.split [.leaf 98313,.leaf 174592776834467266261525494059824834887498191203894282450986838455138889405491,.split [.leaf 98313,.leaf 7788445761701182331397703051876397,.leaf 620278121863866926566684894479499338872915275597786678000982287,.leaf 115792096273862899041886690047286979786749222144773794954172428250261481396269,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 6,.leaf 6,.leaf 6,.leaf 6,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 1099511730293,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 1099511730257,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 0,.split [.leaf 98313,.split [.leaf 98313,.leaf 10,.leaf 464227533466993242654479385,.leaf 10,.leaf 12,.leaf 10,.leaf 12,.leaf 10],.leaf 1649267541001,.leaf 1099511730257,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 0,.leaf 1099511728173,.leaf 0],.leaf 18446745748746897435,.leaf 65599],.split [.leaf 98313,.split [.leaf 14,.split [.leaf 98313,.leaf 155116581825859327982583519163829482232063646181322155678076462615897546273811224951456395260229187444870046060625,.split [.leaf 98313,.leaf 31111781127836854692810625106964412435802027324362113481596192894587931,.leaf 117149038162645872817851799135237888118858551936153945112668401474605649335615,.leaf 309485038067923099823739967,.leaf 16,.leaf 16,.leaf 16,.leaf 16],.leaf 1099511730257,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 14,.leaf 618970047673095927600680053,.leaf 14,.leaf 465436458998377439842896959,.leaf 14,.leaf 65653],.leaf 18,.leaf 18],.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.split [.leaf 98313,.leaf 20,.split [.leaf 98313,.leaf 22,.leaf 24,.leaf 22,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 20,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 0,.leaf 304893008671301388444526234984719124171857,.leaf 0,.leaf 65581,.leaf 0],.split [.leaf 98313,.leaf 0,.leaf 26,.leaf 0,.leaf 131349001419927850228762128004345107680283,.leaf 0,.leaf 26,.leaf 0],.leaf 65599],.leaf 1099511727167]]

private theorem w34p152check : Rejected w34p152rules [w34p152r3,w34p152r2,w34p152r5,w34p152r1,w34p152r4,w34p152r6,w34p152r7] :=
  certify _ _ w34p152tree (by decide +kernel)

theorem w34p152 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p152rules)
    (h3 : D.d * D.g + (D.a * (1-D.c) + (-1)) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (D.d * D.e + (D.a * D.g + (-1)))) = 0)
    (h5 : f 53 * D.a + (f 49 * (1-D.a) + (D.c * D.e + (D.d * (1-D.c) + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1)))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 30 * D.g + (D.d * (1-D.a) + (-1)))) = 0)
    (h6 : f 61 * D.d + (f 58 * D.g + (f 57 * D.e + (D.c * (1-D.a) + (-1)))) = 0)
    (h7 : f 75 * D.d + (f 74 * D.a + (f 71 * D.e + (f 70 * (1-D.a) + (D.c * D.g + (-1))))) = 0)
    : False := by
  apply w34p152check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mdg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mde.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_ma (hf 53)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 30)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 57)) D.rep_mg (hf 58)) D.rep_md (hf 61)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_me (hf 71)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h7

end Letac.Wide
