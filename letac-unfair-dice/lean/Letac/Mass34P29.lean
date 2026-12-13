module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Place33P2

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p29r2 : List Pick := (choose 17 mt [((Quad.plus mde (Quad.plus mag (Quad.opposite mI))),[])])
def w34p29r1 : List Pick := (choose 12 md (choose 9 mg [((Quad.plus mcb (Quad.plus mae (Quad.opposite mI))),[])]))
def w34p29r3 : List Pick := (choose 26 md (choose 23 mg (choose 22 me [((Quad.plus mat (Quad.opposite mI)),[])])))
def w34p29r8 : List Pick := (choose 75 md (choose 74 ma (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])])))
def w34p29r4 : List Pick := (choose 34 mc (choose 31 mt (choose 30 mg (choose 29 me [((Quad.plus mdb (Quad.opposite mI)),[])]))))
def w34p29r6 : List Pick := (choose 53 ma (choose 51 mg (choose 50 me (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])]))))
def w34p29r7 : List Pick := (choose 68 md (choose 67 ma (choose 65 mg (choose 63 mb [((Quad.plus mce (Quad.opposite mI)),[])]))))

def w34p29rules : Rules := [[18, 148], [58, 150], [60, 150], [45, 102], [18, 106], [68, 140], [24, 58], [60, 148], [44, 150], [24, 98], [24, 100], [46, 148], [24, 140, 150], [52, 62], [24, 44, 52], [44, 103], [34, 62, 150], [34, 52], [24, 126, 140], [134, 151], [34, 106], [24, 44, 46], [18, 24, 44]]

private def w34p29tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.leaf 465436458998377426957994029,.split [.leaf 98313,.leaf 130668436767215617761071014443228374076461,.leaf 0,.leaf 0,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 2,.split [.leaf 98313,.leaf 2192252544469777768019231953680846297295854081587,.leaf 868893092556397730172550074666941109149089063571473106893895261328419589559341,.leaf 309485056226437312777655341,.leaf 6,.leaf 6,.leaf 6,.leaf 6,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 2,.leaf 4,.leaf 2,.leaf 464227542978595617006260269,.leaf 2,.leaf 4,.leaf 2,.leaf 18446745224760889441,.leaf 2,.leaf 4,.leaf 2],.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 2,.split [.leaf 98313,.leaf 7788445916443687025898554812109923,.leaf 116696725314063017805654489391490720428091836782396026438691354559366656529507,.leaf 87112298993632350554735414280611866842229,.leaf 6,.leaf 6,.leaf 6,.leaf 6,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 2,.leaf 4,.leaf 2,.leaf 10,.leaf 2,.leaf 4,.leaf 2,.leaf 10,.leaf 2,.leaf 4,.leaf 2],.leaf 0,.leaf 0],.leaf 1099511728245,.leaf 465436458998377426957994011,.leaf 465436458998378526469687323,.leaf 1099511728227,.leaf 1099511728227],.split [.leaf 98313,.split [.leaf 98313,.leaf 464227542690365223674678299,.split [.leaf 98313,.leaf 12,.leaf 14,.leaf 12,.leaf 1649267541001,.leaf 12,.leaf 14,.leaf 12,.leaf 464227542978595617006260251,.leaf 12,.leaf 14,.leaf 12,.leaf 18446745246235725849,.leaf 12,.leaf 14,.leaf 12],.leaf 1099511729745,.leaf 16,.leaf 16,.leaf 16,.leaf 16],.split [.leaf 98313,.split [.leaf 98313,.leaf 12,.split [.leaf 98313,.leaf 18,.leaf 20,.leaf 18,.leaf 6,.leaf 6,.leaf 6,.leaf 6,.leaf 1649267542025,.leaf 18,.leaf 20,.leaf 18,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 12,.leaf 7808728166469130435132735977787419,.leaf 12,.leaf 87112291266034441470259478054814930276379,.leaf 12,.leaf 10,.leaf 12,.leaf 10,.leaf 12,.leaf 10,.leaf 12,.leaf 10,.leaf 12],.leaf 22,.leaf 22,.split [.leaf 98313,.leaf 12,.leaf 4,.leaf 12,.leaf 620278121959646424951180672752670131500750756145818992071774253,.leaf 12,.leaf 4,.leaf 12,.leaf 618671257379394605768748786338303714662974316344159789075632155,.leaf 12,.leaf 4,.leaf 12,.leaf 65561,.leaf 12,.leaf 4,.leaf 12],.leaf 24,.leaf 22,.leaf 22],.leaf 1099511728245,.split [.leaf 98313,.leaf 464227542690365223674678317,.split [.leaf 98313,.leaf 12,.leaf 14,.leaf 12,.leaf 26,.leaf 12,.leaf 26,.leaf 12,.leaf 464227542978595617006260269,.leaf 12,.leaf 14,.leaf 12,.leaf 26,.leaf 12,.leaf 26,.leaf 12],.leaf 1099511729745,.split [.leaf 98313,.leaf 12,.leaf 4,.leaf 12,.leaf 26,.leaf 12,.leaf 26,.leaf 12,.leaf 464227542978595617006260269,.leaf 12,.leaf 4,.leaf 12,.leaf 26,.leaf 12,.leaf 26,.leaf 12],.leaf 24,.leaf 18446745783106636827,.leaf 24],.leaf 28,.leaf 1099511728227,.leaf 1099511728227],.leaf 1099511792667],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 30,.leaf 30,.leaf 30,.leaf 30,.leaf 618671208339536578727468535360109460062043293428417562824283145,.leaf 1099511728221,.leaf 5212579577623517150705276686535779,.leaf 5253145015800840062186818407337095,.leaf 30,.leaf 30,.leaf 30,.leaf 30,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 3659463301878801278426780352945337254717172092937,.leaf 2934421430768323322788313586609349878827974759047,.leaf 131008719053007066507812743326292185780235,.leaf 1099511728153,.leaf 1467210715214020579345969506964104529946913902691,.leaf 1099511728227,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 0,.leaf 0,.leaf 16,.leaf 16,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 7808728161633435803584915419794735,.leaf 0,.leaf 0,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 2,.leaf 32,.leaf 2,.leaf 4,.leaf 2,.leaf 27670117794191576109,.leaf 2,.leaf 4,.leaf 2,.leaf 32,.leaf 2,.leaf 4,.leaf 2],.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 2,.leaf 32,.leaf 2,.leaf 4,.leaf 2,.leaf 10,.leaf 2,.leaf 4,.leaf 2,.leaf 10,.leaf 2,.leaf 4,.leaf 2],.leaf 0,.leaf 0],.leaf 310693954087705438056450093,.leaf 34,.leaf 34,.leaf 34,.leaf 34],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 12,.split [.leaf 30,.leaf 30,.leaf 30,.leaf 30,.split [.leaf 98313,.leaf 36,.leaf 87112293902747694780680632202960136378377,.leaf 36,.leaf 38,.leaf 38,.leaf 38,.leaf 38,.leaf 175045082754344237585258894035251753349867729136708353930339976934369053972489,.leaf 87112293801335651598116407227306351891977,.leaf 2923003407371942098857986570042485225706626322461,.leaf 1099511729287,.leaf 38,.leaf 38,.leaf 38,.leaf 38],.leaf 18,.leaf 20,.leaf 18,.leaf 30,.leaf 30,.leaf 30,.leaf 30,.leaf 40,.leaf 18,.leaf 20,.leaf 18],.leaf 12,.leaf 7788445758074413519465061424369747,.leaf 12,.leaf 412983150934351600468777271648445739095275618172630863425278051,.leaf 12,.leaf 10,.leaf 12,.leaf 10,.leaf 12,.leaf 10,.leaf 12,.leaf 10,.leaf 12],.split [.leaf 98313,.leaf 12,.leaf 14,.leaf 12,.leaf 1649267541001,.leaf 12,.leaf 14,.leaf 12,.leaf 465436468221750026453453833,.leaf 12,.leaf 14,.leaf 12,.leaf 65561,.leaf 12,.leaf 14,.leaf 12],.leaf 65617,.leaf 16,.leaf 16,.leaf 16,.leaf 16],.split [.leaf 98313,.split [.leaf 98313,.leaf 12,.split [.leaf 98313,.leaf 18,.leaf 20,.leaf 18,.leaf 6,.leaf 6,.leaf 6,.leaf 6,.leaf 40,.leaf 18,.leaf 20,.leaf 18,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 12,.split [.leaf 98313,.leaf 18,.leaf 20,.leaf 18,.leaf 6,.leaf 6,.leaf 6,.leaf 6,.leaf 40,.leaf 18,.leaf 20,.leaf 18,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 12,.leaf 1099511728153,.leaf 12,.leaf 10,.leaf 12,.leaf 10,.leaf 12,.leaf 10,.leaf 12,.leaf 10,.leaf 12],.leaf 22,.leaf 22,.split [.leaf 98313,.leaf 12,.leaf 4,.leaf 12,.leaf 32,.leaf 12,.leaf 4,.leaf 12,.leaf 620278146479576506053052236867668762152674613207962354662347053,.leaf 12,.leaf 4,.leaf 12,.leaf 32,.leaf 12,.leaf 4,.leaf 12],.leaf 24,.leaf 22,.leaf 22],.leaf 42,.leaf 34,.leaf 34,.leaf 34,.leaf 34],.split [.leaf 98313,.leaf 44,.split [.leaf 98313,.leaf 464227542690365232264579135,.leaf 0,.leaf 0,.leaf 7808728471118455280648684738547317,.leaf 464227542690365232264579135,.leaf 0,.leaf 0],.leaf 44,.leaf 34,.leaf 34,.leaf 34,.leaf 34]]]

private theorem w34p29check : Rejected w34p29rules [w34p29r2,w34p29r1,w34p29r3,w34p29r8,w34p29r4,w34p29r6,w34p29r7] :=
  certify _ _ w34p29tree (by decide +kernel)

theorem w34p29 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p29rules)
    (h2 : f 17 * (1-D.c) + (D.d * D.e + (D.a * D.g + (-1))) = 0)
    (h1 : f 12 * D.d + (f 9 * D.g + (D.c * (1-D.a) + (D.a * D.e + (-1)))) = 0)
    (h3 : f 26 * D.d + (f 23 * D.g + (f 22 * D.e + (D.a * (1-D.c) + (-1)))) = 0)
    (h8 : f 75 * D.d + (f 74 * D.a + (f 70 * (1-D.a) + (D.c * D.g + (-1)))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 30 * D.g + (f 29 * D.e + (D.d * (1-D.a) + (-1))))) = 0)
    (h6 : f 53 * D.a + (f 51 * D.g + (f 50 * D.e + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1))))) = 0)
    (h7 : f 68 * D.d + (f 67 * D.a + (f 65 * D.g + (f 63 * (1-D.a) + (D.c * D.e + (-1))))) = 0)
    : False := by
  apply w34p29check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mde.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) D.rep_md (hf 12)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 22)) D.rep_mg (hf 23)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h8
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mg (hf 30)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_mg (hf 51)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_mg (hf 65)) D.rep_ma (hf 67)) D.rep_md (hf 68)) (by decide) h7

end Letac.Wide
