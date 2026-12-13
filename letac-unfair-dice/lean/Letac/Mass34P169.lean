module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P94

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p169r3 : List Pick := (choose 22 me [((Quad.plus mdb (Quad.plus mat (Quad.opposite mI))),[])])
def w34p169r5 : List Pick := (choose 43 me [((Quad.plus mcb (Quad.plus mdg (Quad.opposite mI))),[])])
def w34p169r2 : List Pick := (choose 20 mc (choose 17 mt (choose 15 me [((Quad.plus mag (Quad.opposite mI)),[])])))
def w34p169r4 : List Pick := (choose 41 mc (choose 39 ma (choose 35 mb [((Quad.plus mde (Quad.opposite mI)),[])])))
def w34p169r6 : List Pick := (choose 53 ma (choose 50 me (choose 49 mb [((Quad.plus mcg (Quad.plus mdt (Quad.opposite mI))),[])])))
def w34p169r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt (choose 9 mg [((Quad.plus mae (Quad.opposite mI)),[])]))))
def w34p169r7 : List Pick := (choose 68 md (choose 67 ma (choose 65 mg (choose 63 mb [((Quad.plus mce (Quad.opposite mI)),[])]))))

def w34p169rules : Rules := [[30, 78], [30, 82], [44, 78], [44, 82], [24, 44], [26, 100], [34, 106], [40, 70], [70, 131], [34, 134], [34, 136], [26, 86], [30, 134], [30, 136], [30, 40, 86]]

private def w34p169tree : Tree :=
  .split [.leaf 98313,.split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 1108101663771,.leaf 2934421430768315615473286795716998596840829030427,.leaf 1099511729215,.leaf 49135639769059284735708125708731949302481519755684548635,.leaf 65635,.leaf 18446745757336833051,.leaf 65671],.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 464227542690365773430459437,.leaf 4,.leaf 4,.leaf 6,.leaf 6,.leaf 4,.leaf 4],.split [.leaf 98313,.split [.leaf 98313,.leaf 1108101663771,.split [.leaf 98313,.leaf 6799341241296032015326755148491100844983437549357672774289564188198192144290941146139,.leaf 131349006612224867132872270166468579135569,.leaf 310693954375935848567902273,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 1099511729215,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 14,.leaf 4,.leaf 14,.leaf 6,.leaf 14,.leaf 4,.leaf 14],.split [.leaf 98313,.leaf 14,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 1099511727443,.leaf 65653],.split [.leaf 98313,.split [.leaf 98313,.leaf 61491385775205454989527054969906444160708562933260618851,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.split [.leaf 98313,.leaf 87112293801335649180264479767654670864923,.split [.leaf 98313,.split [.leaf 16,.leaf 16,.leaf 10352620146891707845212404626144243455576725317720931551440792780380189,.leaf 5192297330015925236583495052201005,.leaf 16,.leaf 16,.leaf 18,.leaf 18,.leaf 16,.leaf 16,.leaf 20,.leaf 20,.leaf 16,.leaf 16,.leaf 18,.leaf 18],.leaf 36971458577143837961143985239801435051050168193426527265,.leaf 1099511729269,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 22,.leaf 22,.leaf 22,.leaf 22,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 1099511727221,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 4,.leaf 4,.leaf 6,.leaf 6,.leaf 4,.leaf 4],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 12980742620236009671697247703766025,.leaf 1649267510389,.leaf 131349001521339897038094588451832381640211,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 22,.leaf 22,.leaf 22,.leaf 22,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.split [.leaf 98313,.leaf 12980742620236009671697247703766025,.leaf 1649267510389,.split [.leaf 16,.leaf 16,.leaf 416197039282832457863357787893490327862948772493961860168718381,.leaf 87112293801335654015976765424889239769205,.leaf 16,.leaf 16,.leaf 24,.leaf 24,.leaf 16,.leaf 16,.leaf 26,.leaf 26,.leaf 16,.leaf 16,.leaf 24,.leaf 24],.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 22,.leaf 22,.leaf 22,.leaf 22,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 1099511727221,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 14,.leaf 4,.leaf 14,.leaf 6,.leaf 14,.leaf 4,.leaf 14],.leaf 28,.leaf 65617,.leaf 28]]]

private theorem w34p169check : Rejected w34p169rules [w34p169r3,w34p169r5,w34p169r2,w34p169r4,w34p169r6,w34p169r1,w34p169r7] :=
  certify _ _ w34p169tree (by decide +kernel)

theorem w34p169 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p169rules)
    (h3 : f 22 * D.e + (D.d * (1-D.a) + (D.a * (1-D.c) + (-1))) = 0)
    (h5 : f 43 * D.e + (D.c * (1-D.a) + (D.d * D.g + (-1))) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (f 15 * D.e + (D.a * D.g + (-1)))) = 0)
    (h4 : f 41 * D.c + (f 39 * D.a + (f 35 * (1-D.a) + (D.d * D.e + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 50 * D.e + (f 49 * (1-D.a) + (D.c * D.g + (D.d * (1-D.c) + (-1))))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1))))) = 0)
    (h7 : f 68 * D.d + (f 67 * D.a + (f 65 * D.g + (f 63 * (1-D.a) + (D.c * D.e + (-1))))) = 0)
    : False := by
  apply w34p169check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mdb.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 22)) (by decide) h3
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 43)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 15)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mde.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 35)) D.rep_ma (hf 39)) D.rep_mc (hf 41)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_mg (hf 65)) D.rep_ma (hf 67)) D.rep_md (hf 68)) (by decide) h7

end Letac.Wide
