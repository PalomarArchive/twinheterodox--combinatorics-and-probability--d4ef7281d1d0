module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P28

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p165r4 : List Pick := (choose 37 mg [((Quad.plus mcb (Quad.plus mde (Quad.opposite mI))),[])])
def w34p165r3 : List Pick := (choose 23 mg (choose 22 me [((Quad.plus mdb (Quad.plus mat (Quad.opposite mI))),[])]))
def w34p165r5 : List Pick := (choose 46 ma (choose 42 mb [((Quad.plus mce (Quad.plus mdg (Quad.opposite mI))),[])]))
def w34p165r2 : List Pick := (choose 20 mc (choose 19 md (choose 17 mt [((Quad.plus mag (Quad.opposite mI)),[])])))
def w34p165r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt (choose 9 mg [((Quad.plus mae (Quad.opposite mI)),[])]))))
def w34p165r6 : List Pick := (choose 53 ma (choose 51 mg (choose 50 me (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])]))))
def w34p165r7 : List Pick := (choose 75 md (choose 74 ma (choose 71 me (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])]))))
def w34p165r8 : List Pick := (choose 81 maH (choose 79 mgH (choose 78 meH (choose 77 mbH [((Quad.plus mctH (Quad.opposite mIH)),[])]))))

def w34p165rules : Rules := [[44, 75], [38, 46], [25, 40], [40, 98], [40, 100], [40, 46, 102], [20, 106], [46, 92], [45, 74], [24, 41], [38, 74], [40, 74], [84, 143], [98, 157], [100, 159], [18, 162], [18, 148], [18, 150], [99, 156], [101, 158], [34, 106], [74, 150], [26, 84], [74, 92]]

private def w34p165tree : Tree :=
  .split [.split [.leaf 98313,.leaf 0,.split [.split [.leaf 98313,.leaf 464227533827281728240192539,.leaf 2,.leaf 2,.split [.leaf 4,.leaf 4,.leaf 4,.leaf 4,.split [.leaf 98313,.leaf 6,.leaf 8,.leaf 6,.leaf 27670117278795535369,.leaf 6,.leaf 8,.leaf 6,.leaf 110339680432390677460246472211126283572382545948518356049,.leaf 6,.leaf 8,.leaf 6,.leaf 10,.leaf 6,.leaf 8,.leaf 6],.leaf 18446746861143428123,.split [.leaf 98313,.leaf 6,.leaf 8,.leaf 6,.leaf 10,.leaf 6,.leaf 8,.leaf 6,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 310693954087705459531287617,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 1099511730203,.leaf 174905147002239425348539186319192670638179,.leaf 65599,.leaf 65671],.leaf 1099511727441,.leaf 2,.leaf 2],.split [.leaf 98313,.leaf 464227533827281728240192539,.leaf 2,.leaf 2,.leaf 131008716537988125748203978542815362780205,.leaf 65617,.leaf 2,.leaf 2],.leaf 14,.leaf 14],.leaf 0],.split [.leaf 16,.split [.split [.leaf 98313,.split [.leaf 98313,.leaf 88133140942663590845116054496056520544337,.leaf 464227533827281706765323547,.leaf 18446745740156962897,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 87792863808604029101273011968420496871505,.leaf 18446745761631799377,.leaf 618970103229500398267076689,.leaf 65653,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 20,.leaf 20,.leaf 22,.leaf 22,.leaf 20,.leaf 20],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 37067238086946274787463232336142567784716775828400181609,.leaf 179259169855892703854363751545075624783790849459384659762126649288174468562802407109851944017,.split [.leaf 24,.leaf 24,.leaf 521064412055343373483864054128825549035786231696125270290782611238057681230433,.split [.leaf 26,.leaf 26,.leaf 28,.leaf 28,.leaf 26,.leaf 26,.leaf 1099511729197,.leaf 1099511729197,.leaf 26,.leaf 26,.leaf 28,.leaf 28,.leaf 26,.leaf 26,.leaf 30,.leaf 30],.leaf 24,.leaf 24,.leaf 32,.leaf 32,.leaf 24,.leaf 24,.leaf 34,.leaf 34,.leaf 24,.leaf 24,.leaf 32,.leaf 32],.split [.leaf 24,.leaf 24,.leaf 464227542690365232264583177,.split [.leaf 98307,.leaf 1649267544079,.leaf 36,.leaf 36,.leaf 38,.leaf 38,.leaf 36,.leaf 36,.leaf 30,.leaf 30,.leaf 36,.leaf 36,.leaf 38,.leaf 38,.leaf 36,.leaf 36],.leaf 24,.leaf 24,.leaf 32,.leaf 32,.leaf 24,.leaf 24,.leaf 34,.leaf 34,.leaf 24,.leaf 24,.leaf 32,.leaf 32],.leaf 5192297175273411462828543292050511,.leaf 1099511727167,.leaf 36893489813866515847,.leaf 40,.leaf 40,.leaf 40,.leaf 40,.leaf 40,.leaf 40,.leaf 40,.leaf 40],.split [.leaf 98313,.split [.leaf 24,.leaf 24,.leaf 464227542690365773430461449,.leaf 155116558890871527643792223220076974774356464148396130821313534622763700252324151893900352643866677929983143417975,.leaf 24,.leaf 24,.leaf 412983114154455708102106293335057831723236507536102629163734049,.leaf 65653,.leaf 24,.leaf 24,.leaf 42,.leaf 42,.leaf 24,.leaf 24,.leaf 42,.leaf 42],.leaf 1649267511299,.leaf 36875675413587220695279036419865514486580449022459318845,.leaf 465436468509979852849352965,.leaf 2921592004490957014004633822084334637789823359003116758773847231650879352499192566817,.leaf 2934421343656027006434658146359143040615872304245,.leaf 311902879907320067231159687,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 1099511727221,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 44,.leaf 44,.leaf 44,.leaf 44,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 20,.leaf 20,.leaf 22,.leaf 22,.leaf 20,.leaf 20],.leaf 46,.leaf 46],.leaf 16,.split [.leaf 1649267508341,.split [.leaf 98313,.leaf 464227533827281157009542189,.leaf 2,.leaf 2,.leaf 22,.leaf 22,.leaf 2,.leaf 2],.leaf 14,.leaf 14]]]

private theorem w34p165check : Rejected w34p165rules [w34p165r4,w34p165r3,w34p165r5,w34p165r2,w34p165r1,w34p165r6,w34p165r7,w34p165r8] :=
  certify _ _ w34p165tree (by decide +kernel)

theorem w34p165 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p165rules)
    (h4 : f 37 * D.g + (D.c * (1-D.a) + (D.d * D.e + (-1))) = 0)
    (h3 : f 23 * D.g + (f 22 * D.e + (D.d * (1-D.a) + (D.a * (1-D.c) + (-1)))) = 0)
    (h5 : f 46 * D.a + (f 42 * (1-D.a) + (D.c * D.e + (D.d * D.g + (-1)))) = 0)
    (h2 : f 20 * D.c + (f 19 * D.d + (f 17 * (1-D.c) + (D.a * D.g + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1))))) = 0)
    (h6 : f 53 * D.a + (f 51 * D.g + (f 50 * D.e + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1))))) = 0)
    (h7 : f 75 * D.d + (f 74 * D.a + (f 71 * D.e + (f 70 * (1-D.a) + (D.c * D.g + (-1))))) = 0)
    (h8 : f 81 * D.a + (f 79 * D.g + (f 78 * D.e + (f 77 * (1-D.a) + (D.c * (1-D.c) + (-1))))) = 0)
    : False := by
  apply w34p165check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mde.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 37)) (by decide) h4
  · exact finish (addChoice (addChoice ((D.rep_mdb.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 22)) D.rep_mg (hf 23)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 42)) D.rep_ma (hf 46)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 17)) D.rep_md (hf 19)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_mg (hf 51)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_me (hf 71)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 77)) D.rep_meH (hf 78)) D.rep_mgH (hf 79)) D.rep_maH (hf 81)) (by decide) h8

end Letac.Wide
