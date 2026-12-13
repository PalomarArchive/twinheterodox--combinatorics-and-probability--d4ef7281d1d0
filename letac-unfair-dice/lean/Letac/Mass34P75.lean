module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P37

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p75r3 : List Pick := [((Quad.plus mde (Quad.plus mat (Quad.opposite mI))),[])]
def w34p75r2 : List Pick := (choose 20 mc (choose 17 mt (choose 15 me [((Quad.plus mag (Quad.opposite mI)),[])])))
def w34p75r4 : List Pick := (choose 34 mc (choose 31 mt (choose 29 me [((Quad.plus mdb (Quad.opposite mI)),[])])))
def w34p75r6 : List Pick := (choose 53 ma (choose 50 me (choose 49 mb [((Quad.plus mcg (Quad.plus mdt (Quad.opposite mI))),[])])))
def w34p75r7 : List Pick := (choose 61 md (choose 58 mg (choose 57 me [((Quad.plus mcb (Quad.opposite mI)),[])])))
def w34p75r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt (choose 9 mg [((Quad.plus mae (Quad.opposite mI)),[])]))))
def w34p75r8 : List Pick := (choose 68 md (choose 67 ma (choose 65 mg (choose 63 mb [((Quad.plus mce (Quad.opposite mI)),[])]))))

def w34p75rules : Rules := [[30, 122], [26, 114], [62, 106, 114], [68, 98], [24, 58], [34, 122], [34, 106], [34, 134], [34, 136], [58, 68, 100], [40, 116], [98, 122], [30, 40, 100], [30, 40, 58, 68]]

private def w34p75tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 465436459646895824838955015,.leaf 7788445604540825493265517008490541,.leaf 1099511729231,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 309485028700436373109312629,.leaf 1099511727185,.leaf 309485028700436398879116387,.leaf 65635,.leaf 1099511729269,.leaf 65671],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 620278121959646413533200832516703993267949463566337675045738035,.leaf 826627015493969819027514034085914120791961532424932068922160079703894423483838744016890513657533781,.leaf 309485028556321236573066357,.leaf 5192297328806990698000597173507099,.leaf 309485038644384427652781155,.leaf 18446745817466442779,.leaf 1237940067604017575073322083,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 7788445604540825493265517008490541,.leaf 1099511729231,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 7808728011726634459601870908395637,.leaf 7788445604540825493266616520118317,.leaf 1099511729231,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 27670117227255926883,.leaf 12980742463075671568542286070583341,.leaf 87452576188538835251328415407594279113303,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 4,.leaf 7808728020189106261762610133307437,.leaf 4,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 65635,.leaf 1099511729269,.leaf 65671],.leaf 1099511728173,.split [.leaf 98313,.leaf 6,.leaf 88133143417117405330290245855977176009845,.leaf 6,.split [.leaf 98313,.leaf 18446745757336834093,.leaf 37067238098364213113247614864949127880938212549653008411,.leaf 18446745757336834165,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 6,.leaf 1099511729269,.leaf 6],.split [.leaf 98313,.leaf 6,.leaf 1461501726484890941347220863860899625533895183457,.leaf 6,.leaf 309485028700436398879116387,.leaf 6,.leaf 1099511729269,.leaf 6],.leaf 18446745211875985433,.leaf 65599],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 37067238086946233273011871833234056032871881872467136537,.leaf 130668434171067349280791569211098059083797,.split [.leaf 98313,.leaf 27670117227255925769,.leaf 2921592236075125136017914252545704338370607359658190016570777404509790536300287333493,.leaf 309485038644384427652781173,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 87792855857899451171624678417772654464123,.leaf 1099511727185,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 2921592293971169727715859609111179241690526783721719776895607028514854780296950355995,.leaf 6982626807070137570683468385802197762462199346559855582815007698688087,.leaf 1461501726484890921064962375918378401949143865347,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 14,.leaf 14,.leaf 14,.leaf 14],.leaf 97777728859844252838127204343595015139896486230957525064480758100833355357023067534247826775,.leaf 309485038644384427652781173,.leaf 309485037851750897530541083,.leaf 5192297327598074462047074554844259,.leaf 18446745817466442779,.leaf 1237940067604017575073322083,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 36971457115642113858234906048376733908356413374448374043,.split [.leaf 98313,.leaf 110339683349685094741916464361576890182686155980641834027,.leaf 87112293821617896787856465946489177347187,.leaf 309485038644384427652781173,.split [.leaf 98313,.leaf 131008729437600632461759859993896005376009,.leaf 464227533755224147087169581,.leaf 464227533899338751047473269,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 14,.leaf 14,.leaf 14,.leaf 14],.leaf 4384505131474843369321252055628756801957570778211,.leaf 18446745817466442779,.leaf 1237940067604017575073322083,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 10,.leaf 10,.leaf 10,.leaf 10],.split [.leaf 98313,.leaf 464227533466993762345521251,.leaf 304893016459746520295337307785685497057325,.leaf 9281503036075898122777130304366096306178958196896273010158269892487682393427459468281759098110428858978427,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.split [.leaf 98313,.leaf 27670117227255926883,.leaf 464227533466993208294805549,.leaf 5120964810582979844544933343895282225929127170165,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 1099511728173,.leaf 1649267541001,.split [.leaf 98313,.leaf 6,.leaf 18,.leaf 6,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 65561,.leaf 65599],.leaf 1099511727221,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 464227533755223601626320921,.leaf 20,.leaf 20,.leaf 22,.leaf 22,.leaf 20,.leaf 20],.leaf 1467210715214023195777117863039338507171067497589,.leaf 1099511727185,.leaf 310693954592108613501815835,.leaf 65635,.leaf 1099511729269,.leaf 65671],.leaf 1649267541001,.leaf 1099511728173,.split [.leaf 98313,.leaf 6,.leaf 416197002598718261842591583688680689059189786233567215781907501,.leaf 6,.leaf 10406540237879437225392403705667655861083480809059888403556082850827291,.leaf 6,.leaf 1099511729269,.leaf 6],.split [.leaf 98313,.leaf 6,.leaf 18,.leaf 6,.leaf 87452573490978669868517709596945522265211,.leaf 6,.leaf 18,.leaf 6],.leaf 18446745211875985433,.leaf 65599],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 27670117261615665745,.leaf 20,.leaf 20,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 5192297327598073957642206892362869,.leaf 1099511727185,.split [.leaf 98313,.leaf 27670117261615665745,.leaf 20,.leaf 20,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 65635,.leaf 1099511729269,.leaf 65671],.split [.leaf 98313,.split [.leaf 98313,.leaf 27670117261615665745,.leaf 20,.leaf 20,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 24,.leaf 24,.split [.leaf 98313,.leaf 27670117261615665745,.leaf 20,.leaf 20,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 65635,.leaf 24,.leaf 24],.leaf 1099511728173,.leaf 464227533466993745165650037,.leaf 26,.leaf 18446745211875985433,.leaf 26],.leaf 65617,.leaf 65653]]

private theorem w34p75check : Rejected w34p75rules [w34p75r3,w34p75r2,w34p75r4,w34p75r6,w34p75r7,w34p75r1,w34p75r8] :=
  certify _ _ w34p75tree (by decide +kernel)

theorem w34p75 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p75rules)
    (h3 : D.d * D.e + (D.a * (1-D.c) + (-1)) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (f 15 * D.e + (D.a * D.g + (-1)))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 29 * D.e + (D.d * (1-D.a) + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 50 * D.e + (f 49 * (1-D.a) + (D.c * D.g + (D.d * (1-D.c) + (-1))))) = 0)
    (h7 : f 61 * D.d + (f 58 * D.g + (f 57 * D.e + (D.c * (1-D.a) + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1))))) = 0)
    (h8 : f 68 * D.d + (f 67 * D.a + (f 65 * D.g + (f 63 * (1-D.a) + (D.c * D.e + (-1))))) = 0)
    : False := by
  apply w34p75check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mde.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 15)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 57)) D.rep_mg (hf 58)) D.rep_md (hf 61)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_mg (hf 65)) D.rep_ma (hf 67)) D.rep_md (hf 68)) (by decide) h8

end Letac.Wide
