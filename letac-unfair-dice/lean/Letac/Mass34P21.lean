module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P114

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p21r3 : List Pick := (choose 23 mg [((Quad.plus mde (Quad.plus mat (Quad.opposite mI))),[])])
def w34p21r6 : List Pick := (choose 61 md (choose 58 mg [((Quad.plus mcb (Quad.opposite mI)),[])]))
def w34p21r1 : List Pick := (choose 13 mc (choose 10 mt (choose 9 mg [((Quad.plus mdb (Quad.plus mae (Quad.opposite mI))),[])])))
def w34p21r5 : List Pick := (choose 53 ma (choose 51 mg (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])])))
def w34p21r7 : List Pick := (choose 67 ma (choose 65 mg (choose 63 mb [((Quad.plus mce (Quad.opposite mI)),[])])))
def w34p21r2 : List Pick := (choose 20 mc (choose 19 md (choose 17 mt (choose 15 me [((Quad.plus mag (Quad.opposite mI)),[])]))))
def w34p21r4 : List Pick := (choose 48 mc (choose 46 ma (choose 45 mt (choose 42 mb [((Quad.plus mdg (Quad.opposite mI)),[])]))))
def w34p21r8 : List Pick := (choose 75 md (choose 74 ma (choose 71 me (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])]))))

def w34p21rules : Rules := [[26, 126], [98, 122], [18, 102, 122, 134], [18, 130, 134], [30, 91], [84, 122], [18, 92], [96, 130], [34, 106], [18, 38], [40, 126], [30, 134], [38, 102], [102, 122, 130], [18, 26, 130], [18, 116, 122], [106, 116, 130], [102, 116, 122], [18, 26, 116], [96, 116], [40, 116], [18, 116, 134], [18, 46, 106], [20, 92], [38, 46], [20, 134], [20, 106], [26, 46, 130], [46, 102, 106], [46, 122, 130], [46, 148], [46, 150], [46, 116, 122]]

private def w34p21tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.leaf 309485037779693247658035227,.leaf 1103806695451,.leaf 1099511728227,.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.leaf 18446745774516703795,.leaf 0,.leaf 1649267541001,.leaf 0,.leaf 309485038356155133832826925,.leaf 0],.leaf 24615712548161703603174808674499075339802539891429182491,.leaf 18446745757336833051,.split [.leaf 98313,.leaf 0,.leaf 18446745774516703795,.leaf 0,.leaf 621885059908123707462751588784481548332383237878014083906834459,.leaf 0,.leaf 309485038356155133832826925,.leaf 0],.leaf 1099511729179,.leaf 5192297175273420614141912367139867,.leaf 65635],.leaf 311902879907320071526123619,.leaf 65599,.leaf 65671],.split [.leaf 98313,.split [.leaf 98313,.leaf 2,.split [.leaf 98313,.leaf 7788445756865478476478416869756937,.leaf 27670117244435795995,.leaf 2197961535580883852769944730176881297853564162349,.leaf 4,.leaf 4,.leaf 6,.leaf 6],.leaf 2,.split [.leaf 98313,.leaf 1649267541001,.leaf 27670117244435795995,.split [.leaf 98313,.split [.leaf 8,.leaf 8,.leaf 7788445606958677132494783947840117,.leaf 10,.leaf 8,.leaf 8,.leaf 12,.leaf 12,.leaf 8,.leaf 8,.leaf 14,.leaf 10,.leaf 8,.leaf 8,.leaf 12,.leaf 12],.leaf 16,.leaf 16,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 20,.leaf 20,.leaf 16,.leaf 16,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.split [.leaf 98313,.leaf 22,.leaf 16,.leaf 22,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 27670117261615666273,.leaf 22,.leaf 16,.leaf 22,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 1099511730739,.leaf 6,.leaf 6],.leaf 2,.leaf 24519930868942731668783226714727907796142316455725206555,.leaf 2],.leaf 1103806695451,.leaf 1099511728227,.split [.leaf 98313,.leaf 2,.split [.leaf 98313,.leaf 0,.leaf 7808728012935551055844433163554861,.leaf 0,.split [.leaf 98313,.leaf 22,.leaf 27670117248730763273,.leaf 22,.leaf 24,.leaf 22,.leaf 24,.leaf 22,.leaf 130668439464776247371396740501873549743149,.leaf 22,.leaf 10384594186132901514115165018231817,.leaf 22,.leaf 24,.leaf 22,.leaf 24,.leaf 22],.leaf 0,.leaf 26,.leaf 0],.leaf 2,.leaf 5212579582459220645336605563915565,.leaf 2,.leaf 310693954375935831388032375,.leaf 2],.split [.leaf 98313,.leaf 2,.split [.leaf 98313,.leaf 0,.leaf 464227533755224155677102107,.leaf 0,.leaf 4,.leaf 0,.leaf 28,.leaf 0],.leaf 2,.leaf 310693954375935831388032373,.leaf 2,.leaf 310693954375935831388032373,.leaf 2],.leaf 65599,.leaf 65671],.split [.leaf 98313,.leaf 30,.leaf 1103806695451,.leaf 30,.split [.leaf 98313,.leaf 2,.leaf 27670117244435795489,.leaf 2,.split [.leaf 98313,.leaf 0,.leaf 27670117261615665179,.leaf 0,.leaf 466645385106222453759250459,.leaf 0,.leaf 32,.leaf 0],.leaf 2,.leaf 34,.leaf 2],.leaf 36,.leaf 65599,.leaf 36]],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 2203670568206436227421336773001354713134977324041,.leaf 1649267541001,.split [.leaf 8,.leaf 8,.leaf 130668436868627674241810680326151221646383,.leaf 1099511729251,.leaf 8,.leaf 8,.leaf 12,.leaf 12,.leaf 8,.leaf 8,.leaf 38,.leaf 38,.leaf 8,.leaf 8,.leaf 12,.leaf 12],.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 40,.leaf 40,.leaf 40,.leaf 40,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 131008716659682745366164966362217629979161,.leaf 311902879907320067231157365,.leaf 1649267541001,.leaf 65581,.leaf 42,.leaf 42],.leaf 24615711817410928493863699021949573708863393469154004543,.leaf 1099511728149,.leaf 27670117794191576127,.leaf 65557,.leaf 44,.leaf 44],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 2203670568206436227421336773001354713134977324041,.leaf 1649267541001,.split [.leaf 8,.leaf 8,.leaf 131689283786848789901160401482696483739217,.leaf 1099511729251,.leaf 8,.leaf 8,.leaf 46,.leaf 46,.leaf 8,.leaf 8,.leaf 38,.leaf 38,.leaf 8,.leaf 8,.leaf 46,.leaf 46],.leaf 48,.leaf 48,.leaf 48,.leaf 48,.leaf 40,.leaf 40,.leaf 40,.leaf 40,.leaf 48,.leaf 48,.leaf 48,.leaf 48],.split [.leaf 98313,.leaf 61587166752218435527545901141386953176317540527369164555,.leaf 27670117828551316543,.leaf 24711492063673218312603705361179115230747809252638789751,.leaf 48,.leaf 48,.leaf 48,.leaf 48,.leaf 40,.leaf 40,.leaf 40,.leaf 40,.leaf 48,.leaf 48,.leaf 48,.leaf 48],.leaf 311902879907320067231157365,.leaf 50,.leaf 50,.leaf 50,.leaf 50],.split [.leaf 98313,.split [.leaf 98313,.leaf 311902889130692121265771523,.leaf 1649267541001,.leaf 13857412999898543487820860461126038835970757724813191478333098665578615,.leaf 48,.leaf 48,.leaf 48,.leaf 48,.leaf 40,.leaf 40,.leaf 40,.leaf 40,.leaf 48,.leaf 48,.leaf 48,.leaf 48],.leaf 87792858454047882856890420142096974418441,.leaf 1099511729197,.leaf 50,.leaf 50,.leaf 50,.leaf 50],.leaf 1099511728149,.leaf 52,.leaf 52,.leaf 52,.leaf 52],.leaf 10384594035017173846114238577346657,.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.leaf 54,.leaf 0,.leaf 1649267541001,.leaf 0,.leaf 54,.leaf 0],.split [.leaf 98313,.leaf 0,.leaf 54,.leaf 0,.leaf 311902889130692104085901315,.leaf 0,.leaf 54,.leaf 0],.leaf 1099511728149,.leaf 27670117794191576127,.leaf 65557,.leaf 56,.leaf 56],.leaf 36,.leaf 65599,.leaf 36],.split [.leaf 98313,.split [.leaf 98313,.leaf 2,.split [.leaf 98313,.leaf 1472919749540987405032735577796227256629185286665,.leaf 3659463216127644875196433173595500687869006123311,.leaf 58,.leaf 4,.leaf 4,.leaf 6,.leaf 6],.leaf 2,.leaf 44,.leaf 2,.leaf 44,.leaf 2],.split [.leaf 98313,.leaf 2,.split [.leaf 98313,.split [.leaf 98313,.leaf 464227542978596183941911561,.leaf 1649267541001,.split [.leaf 8,.leaf 8,.split [.leaf 98313,.leaf 1093625412044259911482531762219780924891905201244557236861049083573672302618366201565306417020214319,.leaf 174140470860670809765852327547941443734210113153461441979094514222749685258267,.leaf 309485038428212702100951563,.leaf 60,.leaf 60,.leaf 60,.leaf 60,.leaf 62,.leaf 62,.leaf 62,.leaf 62,.leaf 60,.leaf 60,.leaf 60,.leaf 60],.leaf 10,.leaf 8,.leaf 8,.leaf 46,.leaf 46,.leaf 8,.leaf 8,.leaf 15576891049503469602823238488003593,.leaf 10,.leaf 8,.leaf 8,.leaf 46,.leaf 46],.leaf 48,.leaf 48,.leaf 48,.leaf 48,.leaf 20,.leaf 20,.leaf 20,.leaf 20,.leaf 48,.leaf 48,.leaf 48,.leaf 48],.leaf 58,.leaf 58,.leaf 50,.leaf 50,.leaf 50,.leaf 50],.leaf 2,.leaf 52,.leaf 52,.leaf 52,.leaf 52],.leaf 1099511728153,.split [.leaf 98313,.leaf 2,.split [.leaf 98313,.leaf 0,.leaf 54,.leaf 0,.leaf 464227542690365790610329609,.leaf 0,.leaf 54,.leaf 0],.leaf 2,.split [.leaf 98313,.leaf 0,.leaf 54,.leaf 0,.leaf 217780725355971831971082856256975046544409,.leaf 0,.leaf 54,.leaf 0],.leaf 2,.leaf 56,.leaf 2],.split [.leaf 98313,.leaf 2,.split [.leaf 98313,.leaf 0,.leaf 28,.leaf 0,.leaf 4,.leaf 0,.leaf 28,.leaf 0],.leaf 2,.leaf 44,.leaf 2,.leaf 44,.leaf 2],.leaf 65599,.leaf 65671],.leaf 64]]

private theorem w34p21check : Rejected w34p21rules [w34p21r3,w34p21r6,w34p21r1,w34p21r5,w34p21r7,w34p21r2,w34p21r4,w34p21r8] :=
  certify _ _ w34p21tree (by decide +kernel)

theorem w34p21 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p21rules)
    (h3 : f 23 * D.g + (D.d * D.e + (D.a * (1-D.c) + (-1))) = 0)
    (h6 : f 61 * D.d + (f 58 * D.g + (D.c * (1-D.a) + (-1))) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (f 9 * D.g + (D.d * (1-D.a) + (D.a * D.e + (-1))))) = 0)
    (h5 : f 53 * D.a + (f 51 * D.g + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h7 : f 67 * D.a + (f 65 * D.g + (f 63 * (1-D.a) + (D.c * D.e + (-1)))) = 0)
    (h2 : f 20 * D.c + (f 19 * D.d + (f 17 * (1-D.c) + (f 15 * D.e + (D.a * D.g + (-1))))) = 0)
    (h4 : f 48 * D.c + (f 46 * D.a + (f 45 * (1-D.c) + (f 42 * (1-D.a) + (D.d * D.g + (-1))))) = 0)
    (h8 : f 75 * D.d + (f 74 * D.a + (f 71 * D.e + (f 70 * (1-D.a) + (D.c * D.g + (-1))))) = 0)
    : False := by
  apply w34p21check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mde.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 23)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 58)) D.rep_md (hf 61)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_mg (hf 51)) D.rep_ma (hf 53)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_mg (hf 65)) D.rep_ma (hf 67)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 15)) D.rep_mt (hf 17)) D.rep_md (hf 19)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mdg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 42)) D.rep_mt (hf 45)) D.rep_ma (hf 46)) D.rep_mc (hf 48)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_me (hf 71)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h8

end Letac.Wide
