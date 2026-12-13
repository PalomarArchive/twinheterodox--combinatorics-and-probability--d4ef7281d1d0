module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P36

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p79r3 : List Pick := [((Quad.plus mdg (Quad.plus mat (Quad.opposite mI))),[])]
def w34p79r1 : List Pick := (choose 13 mc (choose 10 mt (choose 9 mg [((Quad.plus mae (Quad.opposite mI)),[])])))
def w34p79r4 : List Pick := (choose 34 mc (choose 31 mt (choose 30 mg [((Quad.plus mdb (Quad.opposite mI)),[])])))
def w34p79r6 : List Pick := (choose 53 ma (choose 51 mg (choose 49 mb [((Quad.plus mce (Quad.plus mdt (Quad.opposite mI))),[])])))
def w34p79r7 : List Pick := (choose 61 md (choose 58 mg (choose 57 me [((Quad.plus mcb (Quad.opposite mI)),[])])))
def w34p79r2 : List Pick := (choose 20 mc (choose 19 md (choose 17 mt (choose 15 me [((Quad.plus mag (Quad.opposite mI)),[])]))))
def w34p79r8 : List Pick := (choose 75 md (choose 74 ma (choose 71 me (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])]))))

def w34p79rules : Rules := [[18, 122], [40, 116], [62, 106, 116], [68, 98], [38, 60], [20, 122], [20, 106], [20, 148], [20, 150], [60, 68, 102], [26, 114], [98, 122], [18, 26, 102], [18, 26, 60, 68]]

private def w34p79tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 7788445604540825493265517008490577,.leaf 2209379516101689542222816956688759598586861359129,.leaf 1099511729195,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 309485028700436373109312629,.leaf 1099511727149,.leaf 309485028700436398879116351,.leaf 65599,.leaf 1099511729269,.leaf 65671],.split [.leaf 98313,.split [.leaf 98313,.leaf 7788445604540825493265517008490577,.split [.leaf 98313,.leaf 6982626807070137666465170440696041285560406106283952724991724287530547,.leaf 32216489469382937540474019128176846048996920796579064500065590089047640168644350026829008212128736718525745,.leaf 309485028556321236573066357,.leaf 5192297328806990698000597173507099,.leaf 18446745791696573503,.leaf 18446745774516769819,.leaf 1237940067604017575073322047,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 1099511729195,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 7788445604540825493266616520118353,.leaf 465436459286608365750423669,.leaf 1099511729195,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 131349001419927851437688091734179538112593,.leaf 27670117227255926847,.leaf 1099511729195,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 27742174855653593169,.leaf 4,.leaf 4,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 65599,.leaf 1099511729269,.leaf 65671],.leaf 1099511728209,.split [.leaf 98313,.leaf 6,.leaf 5192297175273420325910986459614325,.leaf 6,.split [.leaf 98313,.leaf 2209379559657824821069694451388664715337401471003,.leaf 18446745757336834129,.leaf 18446745757336834165,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 6,.leaf 1099511729269,.leaf 6],.split [.leaf 98313,.leaf 6,.leaf 87112291266034442679185441784619295935549,.leaf 6,.leaf 309485028700436398879116351,.leaf 6,.leaf 1099511729269,.leaf 6],.leaf 18446745211875985433,.leaf 65635],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 130668434171067349280791569211098059083797,.leaf 37067238086946233273011871833234056032871881872467136537,.split [.leaf 98313,.leaf 130668434191349590843763464516574008940041,.leaf 10379580289605299980384816598489399814949275805146381998014718015542645,.leaf 309485038644384427652781173,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 87792855857899451171624678417772654464123,.leaf 1099511727149,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.split [.leaf 98313,.split [.leaf 98313,.leaf 2929180728991681016226888136495575201069728943351207957604190390981789614173617295387,.split [.leaf 98313,.split [.leaf 98313,.leaf 7808728161633427228731826201794587,.leaf 49143497785741883797573788338331783065219394896947617278226276151825605037531528140144416819,.leaf 1461501726484890921064962375918378401949143865347,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 14,.leaf 14,.leaf 14,.leaf 14],.leaf 551084753045324624848179983009065635462951252092159169780955854863830536100526960856357825545344051,.leaf 309485038644384427652781173,.leaf 1234128479769633237860881424535975825045650440907731830376207387,.leaf 309485037779693273427842111,.leaf 18446745774516769819,.leaf 1237940067604017575073322047,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.split [.leaf 98313,.leaf 464227533466993242654479439,.leaf 615656356207675074612919115620808081052311582838174182149117953497228063162427931976148205042304874122900897174645,.leaf 309485038644384427652781173,.split [.leaf 98313,.leaf 131008729437600632461759859993896005376009,.leaf 7788445606958686644097222724130897,.leaf 27670117244435798097,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 14,.leaf 14,.leaf 14,.leaf 14],.leaf 18446745744451933247,.leaf 18446745774516769819,.leaf 1237940067604017575073322047,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 10,.leaf 10,.leaf 10,.leaf 10],.split [.leaf 98313,.leaf 3653754268912966577418505012842401287613519794257,.leaf 3653754268912966577418505012842401288163275477055,.leaf 9281503036075898122777130304366096306178958196896273010158269892487682393427459468281759098110428858978427,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.split [.leaf 98313,.leaf 464227533466993208294805585,.leaf 27670117227255926847,.leaf 7808728011726634459601295382777971,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 1099511728209,.leaf 1649267541001,.split [.leaf 98313,.leaf 6,.leaf 18,.leaf 6,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 18446745211875985433,.leaf 65635],.leaf 1099511727221,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 20,.leaf 464227533755223601626320921,.leaf 20,.leaf 22,.leaf 20,.leaf 22,.leaf 20],.leaf 20732199398415006522800316882697488403472019570334377277731768142957649,.leaf 1099511727149,.leaf 131349004036358683055216745192759987768347,.leaf 65599,.leaf 1099511729269,.leaf 65671],.leaf 1649267541001,.leaf 1099511728209,.split [.leaf 98313,.leaf 6,.leaf 1478628697095947927755054132885545071909835934837,.leaf 6,.leaf 5192297175273420614141366906227733,.leaf 6,.leaf 1099511729269,.leaf 6],.split [.leaf 98313,.leaf 6,.leaf 18,.leaf 6,.leaf 10236220887648594816634247254163311197914047220763,.leaf 6,.leaf 18,.leaf 6],.leaf 18446745211875985433,.leaf 65635],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 20,.leaf 27670117261615665709,.leaf 20,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 24711492794424078832791488035158747748667404465186376827,.leaf 1099511727149,.split [.leaf 98313,.leaf 20,.leaf 27670117261615665709,.leaf 20,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 65599,.leaf 1099511729269,.leaf 65671],.split [.leaf 98313,.split [.leaf 98313,.leaf 20,.leaf 27670117261615665709,.leaf 20,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 24,.leaf 24,.split [.leaf 98313,.leaf 20,.leaf 27670117261615665709,.leaf 20,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 65599,.leaf 24,.leaf 24],.leaf 1099511728209,.leaf 464227533466993745165650037,.leaf 26,.leaf 18446745211875985433,.leaf 26],.leaf 65581,.leaf 65653]]

private theorem w34p79check : Rejected w34p79rules [w34p79r3,w34p79r1,w34p79r4,w34p79r6,w34p79r7,w34p79r2,w34p79r8] :=
  certify _ _ w34p79tree (by decide +kernel)

theorem w34p79 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p79rules)
    (h3 : D.d * D.g + (D.a * (1-D.c) + (-1)) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1)))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 30 * D.g + (D.d * (1-D.a) + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 51 * D.g + (f 49 * (1-D.a) + (D.c * D.e + (D.d * (1-D.c) + (-1))))) = 0)
    (h7 : f 61 * D.d + (f 58 * D.g + (f 57 * D.e + (D.c * (1-D.a) + (-1)))) = 0)
    (h2 : f 20 * D.c + (f 19 * D.d + (f 17 * (1-D.c) + (f 15 * D.e + (D.a * D.g + (-1))))) = 0)
    (h8 : f 75 * D.d + (f 74 * D.a + (f 71 * D.e + (f 70 * (1-D.a) + (D.c * D.g + (-1))))) = 0)
    : False := by
  apply w34p79check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mdg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 30)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mce.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_mg (hf 51)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 57)) D.rep_mg (hf 58)) D.rep_md (hf 61)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 15)) D.rep_mt (hf 17)) D.rep_md (hf 19)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_me (hf 71)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h8

end Letac.Wide
