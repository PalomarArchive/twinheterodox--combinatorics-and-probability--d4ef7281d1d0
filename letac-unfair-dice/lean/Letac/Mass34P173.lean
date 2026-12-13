module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P58

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p173r3 : List Pick := [((Quad.plus mce (Quad.plus mdg (Quad.plus mat (Quad.opposite mI)))),[])]
def w34p173r5 : List Pick := (choose 37 mg [((Quad.plus mcb (Quad.plus mde (Quad.opposite mI))),[])])
def w34p173r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt [((Quad.plus mae (Quad.opposite mI)),[])])))
def w34p173r2 : List Pick := (choose 20 mc (choose 19 md (choose 17 mt [((Quad.plus mag (Quad.opposite mI)),[])])))
def w34p173r7 : List Pick := (choose 75 md (choose 74 ma (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])])))
def w34p173r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL (choose 2 mgL [((Quad.plus mabL (Quad.opposite mIL)),[])]))))

def w34p173rules : Rules := [[20, 148], [20, 38, 150], [25, 40], [24, 41], [4, 6, 24], [10, 27], [12, 140], [4, 148], [6, 148], [4, 150], [26, 38, 140], [11, 26], [34, 38, 148], [74, 150], [38, 74], [24, 74], [74, 148]]

private def w34p173tree : Tree :=
  .split [.split [.split [.leaf 98313,.split [.leaf 98313,.leaf 2192252589046767733250116604495253506803858738443,.split [.leaf 98313,.leaf 130668436888910227707644036206482526638601,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 87452578683275990213008502974454368930843,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.split [.leaf 6,.leaf 6,.leaf 6,.leaf 6,.split [.leaf 98313,.split [.leaf 98311,.leaf 9818002050322052521456967278180855617164266745333283265030522153836252386036598711748467856688279035813798226550803943820480538473600045,.leaf 2203670655318724755330010269188149828697345561645,.leaf 8,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.split [.leaf 98311,.leaf 14,.leaf 16,.leaf 14,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 27670117781306673667,.leaf 14,.leaf 16,.leaf 14,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 310693963599307344256797699,.split [.leaf 98311,.leaf 18,.leaf 1083197581068032594124280877,.leaf 18,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 311902880267608063190602011,.leaf 18,.leaf 1099511730441,.leaf 18,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 1099511729251,.leaf 18446745765926768667,.leaf 65635],.leaf 65617,.leaf 1099511728227,.leaf 65635],.split [.leaf 6,.leaf 6,.leaf 6,.leaf 6,.split [.leaf 98313,.split [.leaf 98311,.leaf 3653754182481247914801332122826523092440473243675,.leaf 1083197553686144664983539739,.leaf 8,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 0,.leaf 0,.split [.leaf 98311,.leaf 18,.leaf 1083197553686144664983539739,.leaf 18,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 311902880267608063190602011,.leaf 18,.leaf 1099511730441,.leaf 18,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 1099511729251,.leaf 0,.leaf 0],.leaf 1099511729489,.leaf 1099511728227,.leaf 65635],.split [.leaf 98313,.leaf 7788445758074413591522633987460397,.split [.leaf 98313,.leaf 20,.split [.leaf 22,.leaf 22,.leaf 22,.leaf 22,.leaf 27670117781306673667,.leaf 14,.leaf 16,.leaf 14,.leaf 22,.leaf 22,.leaf 22,.leaf 22,.leaf 1099511730203,.leaf 14,.leaf 16,.leaf 14],.leaf 20,.split [.leaf 22,.leaf 22,.leaf 22,.leaf 22,.leaf 311902880267608063190602011,.leaf 18,.leaf 87112291225469627098650912869890406846485,.leaf 18,.leaf 22,.leaf 22,.leaf 22,.leaf 22,.leaf 1099511730203,.leaf 18,.leaf 65563,.leaf 18],.leaf 20,.leaf 18446745748746899483,.leaf 20],.split [.leaf 98313,.leaf 20,.leaf 24,.leaf 20,.split [.leaf 22,.leaf 22,.leaf 22,.leaf 22,.leaf 464227533755223588741420363,.leaf 18,.leaf 311902880267608063190602011,.leaf 18,.leaf 22,.leaf 22,.leaf 22,.leaf 22,.leaf 1099511730203,.leaf 18,.leaf 65563,.leaf 18],.leaf 20,.leaf 24,.leaf 20],.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 1099511727407,.leaf 1099511727131,.leaf 65599],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 1649267541001,.leaf 0,.leaf 0,.leaf 26,.leaf 26,.leaf 0,.leaf 0],.leaf 28,.leaf 28,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 30,.leaf 30,.split [.leaf 98313,.split [.leaf 98313,.leaf 1649267541001,.leaf 32,.leaf 32,.leaf 26,.leaf 26,.leaf 32,.leaf 32],.leaf 28,.leaf 28,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 65581,.leaf 30,.leaf 30]]]

private theorem w34p173check : Rejected w34p173rules [w34p173r3,w34p173r5,w34p173r1,w34p173r2,w34p173r7,w34p173r0] :=
  certify _ _ w34p173tree (by decide +kernel)

theorem w34p173 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p173rules)
    (h3 : D.c * D.e + (D.d * D.g + (D.a * (1-D.c) + (-1))) = 0)
    (h5 : f 37 * D.g + (D.c * (1-D.a) + (D.d * D.e + (-1))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (D.a * D.e + (-1)))) = 0)
    (h2 : f 20 * D.c + (f 19 * D.d + (f 17 * (1-D.c) + (D.a * D.g + (-1)))) = 0)
    (h7 : f 75 * D.d + (f 74 * D.a + (f 70 * (1-D.a) + (D.c * D.g + (-1)))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 2 * D.g + (D.a * (1-D.a) + (-1))))) = 0)
    : False := by
  apply w34p173check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mce.add (D.rep_mdg.add (D.rep_mat.add D.rep_mI.neg))).init (f := literal f)) (by decide) h3
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mde.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 37)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 17)) D.rep_md (hf 19)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_mgL (hf 2)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0

end Letac.Wide
