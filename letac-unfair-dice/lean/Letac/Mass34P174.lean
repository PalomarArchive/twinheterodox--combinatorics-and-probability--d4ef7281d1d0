module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis25P31

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p174r3 : List Pick := [((Quad.plus mdg (Quad.plus mat (Quad.opposite mI))),[])]
def w34p174r5 : List Pick := (choose 37 mg [((Quad.plus mcb (Quad.plus mde (Quad.opposite mI))),[])])
def w34p174r1 : List Pick := (choose 13 mc (choose 10 mt [((Quad.plus mae (Quad.opposite mI)),[])]))
def w34p174r4 : List Pick := (choose 34 mc (choose 31 mt (choose 30 mg [((Quad.plus mdb (Quad.opposite mI)),[])])))
def w34p174r6 : List Pick := (choose 53 ma (choose 51 mg (choose 49 mb [((Quad.plus mce (Quad.plus mdt (Quad.opposite mI))),[])])))
def w34p174r7 : List Pick := (choose 75 md (choose 74 ma (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])])))

def w34p174rules : Rules := [[20, 106], [26, 98], [26, 102], [20, 148], [20, 150], [60, 68, 74], [26, 68, 74]]

private def w34p174tree : Tree :=
  .split [.split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 1108101663771,.leaf 825966228308910656908481581545667710688551457552684909175541883,.leaf 311902879907320105885864053,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 5846006855577749892929060652104945465527665528877,.leaf 309485037779693256247971957,.leaf 311902879907320105885864053,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 18446745757336833105,.leaf 1649267541001,.leaf 309485028628379895762881617,.leaf 1099511728155,.leaf 65635],.split [.leaf 98313,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 2,.leaf 131349004016076280705111129371464557564021,.leaf 2,.leaf 4,.leaf 2],.leaf 1649267541001,.leaf 18446745757336833105,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 2,.leaf 24615711086660066272271991883026674794059804419035336731,.leaf 2,.leaf 4,.leaf 2],.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 2,.leaf 5212579582459239380311068310081653,.leaf 2,.leaf 4,.leaf 2],.leaf 1099511728155,.leaf 65635],.leaf 18446745744451930157],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 131008729437601101524949912123511895462921,.leaf 6,.leaf 6,.leaf 8,.leaf 8,.leaf 6,.leaf 6],.leaf 87792855857899451171624678417789834334331,.leaf 311902879907320067231158335,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.split [.leaf 98313,.split [.leaf 98313,.leaf 131008729437601101524949912123511895462921,.leaf 6,.leaf 6,.leaf 8,.leaf 8,.leaf 6,.leaf 6],.leaf 9281502762669541101298080561009247380583797900534013864581073223529517436563906743578494712131580495827067,.leaf 87792855857899451171615382988137466794101,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 1099511729233,.leaf 131008729437601091853542778745691834649681,.leaf 10,.leaf 18446745229055855641,.leaf 10],.split [.leaf 98313,.leaf 464227542690365223674678281,.leaf 1649267541001,.leaf 5192297186153753423019684627975193,.leaf 131008724245304233318715366388501605354577,.leaf 12,.leaf 18446745229055855641,.leaf 65635],.leaf 65581]]]

private theorem w34p174check : Rejected w34p174rules [w34p174r3,w34p174r5,w34p174r1,w34p174r4,w34p174r6,w34p174r7] :=
  certify _ _ w34p174tree (by decide +kernel)

theorem w34p174 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p174rules)
    (h3 : D.d * D.g + (D.a * (1-D.c) + (-1)) = 0)
    (h5 : f 37 * D.g + (D.c * (1-D.a) + (D.d * D.e + (-1))) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (D.a * D.e + (-1))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 30 * D.g + (D.d * (1-D.a) + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 51 * D.g + (f 49 * (1-D.a) + (D.c * D.e + (D.d * (1-D.c) + (-1))))) = 0)
    (h7 : f 75 * D.d + (f 74 * D.a + (f 70 * (1-D.a) + (D.c * D.g + (-1)))) = 0)
    : False := by
  apply w34p174check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mdg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) (by decide) h3
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mde.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 37)) (by decide) h5
  · exact finish (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 30)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mce.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_mg (hf 51)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h7

end Letac.Wide
