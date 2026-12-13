module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P29

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p30r2 : List Pick := (choose 19 md [((Quad.plus mce (Quad.plus mag (Quad.opposite mI))),[])])
def w34p30r1 : List Pick := (choose 12 md (choose 9 mg [((Quad.plus mcb (Quad.plus mae (Quad.opposite mI))),[])]))
def w34p30r3 : List Pick := (choose 26 md (choose 23 mg (choose 22 me [((Quad.plus mat (Quad.opposite mI)),[])])))
def w34p30r8 : List Pick := (choose 75 md (choose 74 ma (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])])))
def w34p30r4 : List Pick := (choose 34 mc (choose 31 mt (choose 30 mg (choose 29 me [((Quad.plus mdb (Quad.opposite mI)),[])]))))
def w34p30r5 : List Pick := (choose 39 ma (choose 38 mt (choose 37 mg (choose 35 mb [((Quad.plus mde (Quad.opposite mI)),[])]))))
def w34p30r7 : List Pick := (choose 53 ma (choose 51 mg (choose 50 me (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])]))))

def w34p30rules : Rules := [[24, 58], [24, 70], [59, 74], [44, 78], [68, 140], [60, 148], [24, 140, 150], [24, 98], [24, 100], [46, 148], [60, 150], [52, 62], [24, 44, 52], [38, 58], [38, 60], [38, 70], [38, 100], [38, 102], [18, 78], [18, 148], [18, 38, 150], [38, 44, 52], [38, 46, 52], [24, 38, 62, 76], [62, 76, 148], [24, 38, 44, 46]]

private def w34p30tree : Tree :=
  .split [.split [.leaf 98313,.leaf 18446745203286115407,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 4,.leaf 7788445761701191266538788229321755,.leaf 2,.leaf 4,.leaf 4,.leaf 6,.leaf 2,.leaf 4,.leaf 4,.leaf 6,.leaf 2,.leaf 4,.leaf 4],.leaf 0,.leaf 1649267544073,.leaf 0,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 4,.leaf 464227533466993234064544867,.leaf 2,.leaf 4,.leaf 4,.leaf 6,.leaf 2,.leaf 4,.leaf 4,.leaf 6,.leaf 2,.leaf 4,.leaf 4],.leaf 0,.leaf 8,.leaf 0,.leaf 8,.leaf 0,.leaf 8,.leaf 0,.leaf 8,.leaf 0],.split [.leaf 98313,.leaf 0,.leaf 10,.leaf 0,.leaf 1649267544073,.leaf 0,.leaf 10,.leaf 0,.leaf 27670117794191576091,.leaf 0,.leaf 10,.leaf 0,.leaf 65561,.leaf 0,.leaf 10,.leaf 0],.leaf 1099511729161,.leaf 27670117777011705865,.leaf 12,.split [.leaf 98313,.leaf 0,.leaf 10,.leaf 0,.leaf 464227533539050763678093339,.leaf 0,.leaf 10,.leaf 0,.leaf 27670117794191576091,.leaf 0,.leaf 10,.leaf 0,.leaf 65561,.leaf 0,.leaf 10,.leaf 0],.leaf 12],.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 4,.leaf 2197961751660197313289384091908691937469938308123,.leaf 2,.leaf 4,.leaf 4,.split [.leaf 98313,.leaf 14,.leaf 16,.leaf 14,.leaf 130668434414456272987092856004061922695177,.leaf 14,.leaf 16,.leaf 14,.leaf 1649267543049,.leaf 14,.leaf 16,.leaf 14,.leaf 5212579577623517943338884118190107,.leaf 14,.leaf 16,.leaf 14],.leaf 2,.leaf 4,.leaf 4,.split [.leaf 98313,.leaf 14,.leaf 16,.leaf 14,.leaf 1373439794594771158918321520840212980845115967553124521141071822136847047854218477217572168768067593,.leaf 14,.leaf 16,.leaf 14,.leaf 1649267508287,.leaf 14,.leaf 16,.leaf 14,.leaf 5212579577623517943338884118190107,.leaf 14,.leaf 16,.leaf 14],.leaf 2,.leaf 4,.leaf 4],.leaf 0,.leaf 1649267544073,.leaf 0,.leaf 1099511728153,.leaf 0,.leaf 8,.leaf 0,.leaf 8,.leaf 0,.leaf 8,.leaf 0,.leaf 8,.leaf 0],.leaf 18,.leaf 18,.split [.leaf 98313,.leaf 0,.leaf 20,.leaf 0,.leaf 1649267544073,.leaf 0,.leaf 20,.leaf 0,.leaf 464227542762422800532736009,.leaf 0,.leaf 20,.leaf 0,.leaf 65561,.leaf 0,.leaf 20,.leaf 0],.leaf 12,.leaf 18,.leaf 18],.leaf 1099511728245,.split [.leaf 98313,.leaf 130668436767215615343219879617123995192329,.leaf 5212579739619568115981545201830927,.leaf 1099511729161,.split [.leaf 98313,.leaf 0,.leaf 20,.leaf 0,.leaf 22,.leaf 0,.leaf 22,.leaf 0,.leaf 464227542978595617006260233,.leaf 0,.leaf 20,.leaf 0,.leaf 22,.leaf 0,.leaf 22,.leaf 0],.leaf 12,.leaf 88133138224820392052939259909998056213513,.leaf 12],.leaf 24,.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.leaf 27742175353869764637,.leaf 0,.leaf 22,.leaf 0,.leaf 22,.leaf 0,.leaf 8,.leaf 0,.leaf 8,.leaf 0,.leaf 22,.leaf 0,.leaf 22,.leaf 0],.leaf 18,.leaf 18,.leaf 1649267508299,.leaf 12,.leaf 18,.leaf 18],.leaf 24],.leaf 1099511727203],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 26,.leaf 28,.leaf 26,.split [.leaf 98313,.leaf 30,.leaf 4,.leaf 4,.split [.leaf 98313,.leaf 411376164424918235851178675722088344426602832310570475883402781,.leaf 32,.leaf 32,.leaf 34,.leaf 34,.leaf 32,.leaf 32,.leaf 1649267543049,.leaf 24711492057964228562627149141452630329976784349107951881,.leaf 32,.leaf 32,.leaf 34,.leaf 34,.leaf 32,.leaf 32],.leaf 30,.leaf 4,.leaf 4,.leaf 36,.leaf 36,.leaf 4,.leaf 4,.leaf 36,.leaf 36,.leaf 4,.leaf 4],.leaf 26,.leaf 28,.leaf 26,.leaf 8,.leaf 26,.leaf 28,.leaf 26,.leaf 8,.leaf 26,.leaf 28,.leaf 26],.leaf 38,.leaf 38,.leaf 465436468221750017863519241,.leaf 40,.leaf 38,.leaf 38],.split [.leaf 98313,.leaf 27670117777011705901,.leaf 38,.leaf 38,.leaf 40,.leaf 40,.leaf 38,.leaf 38],.split [.leaf 98313,.split [.leaf 98313,.leaf 26,.leaf 28,.leaf 26,.split [.leaf 98313,.leaf 30,.leaf 4,.leaf 4,.leaf 27670117261615665197,.leaf 30,.leaf 4,.leaf 4,.leaf 36,.leaf 36,.leaf 4,.leaf 4,.leaf 36,.leaf 36,.leaf 4,.leaf 4],.leaf 26,.leaf 28,.leaf 26,.leaf 8,.leaf 26,.leaf 28,.leaf 26,.leaf 8,.leaf 26,.leaf 28,.leaf 26],.leaf 38,.leaf 38,.leaf 40,.leaf 40,.leaf 38,.leaf 38],.split [.leaf 98313,.split [.leaf 98313,.leaf 26,.leaf 28,.leaf 26,.leaf 22,.leaf 26,.leaf 28,.leaf 26,.leaf 8,.leaf 26,.leaf 28,.leaf 26,.leaf 22,.leaf 26,.leaf 28,.leaf 26],.leaf 38,.leaf 38,.leaf 40,.leaf 40,.leaf 38,.leaf 38],.leaf 42,.leaf 44,.leaf 42],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.leaf 28,.leaf 0,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 4,.leaf 46,.leaf 2,.leaf 4,.leaf 4,.leaf 6,.leaf 2,.leaf 4,.leaf 4,.leaf 6,.leaf 2,.leaf 4,.leaf 4],.leaf 0,.leaf 28,.leaf 0,.leaf 8,.leaf 0,.leaf 28,.leaf 0,.leaf 8,.leaf 0,.leaf 28,.leaf 0],.split [.leaf 98313,.leaf 0,.leaf 28,.leaf 0,.leaf 1649267541001,.leaf 0,.leaf 28,.leaf 0,.leaf 7808728161633435803585465175576585,.leaf 0,.leaf 28,.leaf 0,.leaf 65561,.leaf 0,.leaf 28,.leaf 0],.leaf 65617,.leaf 27670117777011705865,.leaf 12,.split [.leaf 98313,.leaf 0,.leaf 28,.leaf 0,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 4,.leaf 48,.leaf 2,.leaf 4,.leaf 4,.leaf 6,.leaf 2,.leaf 4,.leaf 4,.leaf 6,.leaf 2,.leaf 4,.leaf 4],.leaf 0,.leaf 28,.leaf 0,.leaf 465436468221751125965081609,.leaf 0,.leaf 28,.leaf 0,.leaf 65561,.leaf 0,.leaf 28,.leaf 0],.leaf 12],.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.leaf 28,.leaf 0,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 4,.leaf 46,.leaf 2,.leaf 4,.leaf 4,.leaf 86011320269357149865179616965765033925800134960350434331,.leaf 2,.leaf 4,.leaf 4,.leaf 46,.leaf 2,.leaf 4,.leaf 4],.leaf 0,.leaf 28,.leaf 0,.leaf 8,.leaf 0,.leaf 28,.leaf 0,.leaf 8,.leaf 0,.leaf 28,.leaf 0],.leaf 18,.leaf 18,.split [.leaf 98313,.leaf 0,.leaf 28,.leaf 0,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 4,.leaf 46,.leaf 2,.leaf 4,.leaf 4,.leaf 1033261223949916516669860433217486867177904599081371753112540205,.leaf 2,.leaf 4,.leaf 4,.leaf 46,.leaf 2,.leaf 4,.leaf 4],.leaf 0,.leaf 28,.leaf 0,.leaf 465436468221749459517802525,.leaf 0,.leaf 28,.leaf 0,.leaf 65561,.leaf 0,.leaf 28,.leaf 0],.leaf 12,.leaf 18,.leaf 18],.leaf 50,.split [.leaf 98313,.leaf 27670117777011705901,.split [.leaf 98313,.leaf 0,.leaf 28,.leaf 0,.leaf 22,.leaf 0,.leaf 28,.leaf 0,.leaf 27670117794191576109,.leaf 0,.leaf 28,.leaf 0,.leaf 22,.leaf 0,.leaf 28,.leaf 0],.leaf 65617,.leaf 131008716598835505674886657815519132978739,.leaf 12,.leaf 1099511727185,.leaf 12],.leaf 24,.leaf 44,.leaf 24],.leaf 1099511727183]]

private theorem w34p30check : Rejected w34p30rules [w34p30r2,w34p30r1,w34p30r3,w34p30r8,w34p30r4,w34p30r5,w34p30r7] :=
  certify _ _ w34p30tree (by decide +kernel)

theorem w34p30 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p30rules)
    (h2 : f 19 * D.d + (D.c * D.e + (D.a * D.g + (-1))) = 0)
    (h1 : f 12 * D.d + (f 9 * D.g + (D.c * (1-D.a) + (D.a * D.e + (-1)))) = 0)
    (h3 : f 26 * D.d + (f 23 * D.g + (f 22 * D.e + (D.a * (1-D.c) + (-1)))) = 0)
    (h8 : f 75 * D.d + (f 74 * D.a + (f 70 * (1-D.a) + (D.c * D.g + (-1)))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 30 * D.g + (f 29 * D.e + (D.d * (1-D.a) + (-1))))) = 0)
    (h5 : f 39 * D.a + (f 38 * (1-D.c) + (f 37 * D.g + (f 35 * (1-D.a) + (D.d * D.e + (-1))))) = 0)
    (h7 : f 53 * D.a + (f 51 * D.g + (f 50 * D.e + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1))))) = 0)
    : False := by
  apply w34p30check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mce.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 19)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) D.rep_md (hf 12)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 22)) D.rep_mg (hf 23)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h8
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mg (hf 30)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mde.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 35)) D.rep_mg (hf 37)) D.rep_mt (hf 38)) D.rep_ma (hf 39)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_mg (hf 51)) D.rep_ma (hf 53)) (by decide) h7

end Letac.Wide
