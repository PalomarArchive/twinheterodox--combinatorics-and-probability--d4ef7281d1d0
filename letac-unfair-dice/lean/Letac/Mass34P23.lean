module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P50

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p23r3 : List Pick := (choose 23 mg [((Quad.plus mce (Quad.plus mat (Quad.opposite mI))),[])])
def w34p23r1 : List Pick := (choose 13 mc (choose 10 mt (choose 9 mg [((Quad.plus mdb (Quad.plus mae (Quad.opposite mI))),[])])))
def w34p23r2 : List Pick := (choose 20 mc (choose 19 md (choose 17 mt [((Quad.plus mag (Quad.opposite mI)),[])])))
def w34p23r6 : List Pick := (choose 53 ma (choose 51 mg (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])])))
def w34p23r7 : List Pick := (choose 61 md (choose 58 mg (choose 57 me [((Quad.plus mcb (Quad.opposite mI)),[])])))
def w34p23r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL (choose 2 mgL [((Quad.plus mabL (Quad.opposite mIL)),[])]))))

def w34p23rules : Rules := [[98, 122], [4, 12, 46], [10, 12, 114], [10, 98], [12, 98], [34, 106], [18, 38], [40, 46], [10, 20, 122], [20, 106], [38, 46], [26, 114], [18, 26, 46]]

private def w34p23tree : Tree :=
  .split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 3659463216808212103774846092173399348192202559499,.leaf 10406540032191330780347931195110234455471236233243049813380251449889071,.leaf 24711492794423993421912198582905461822489768385866469389,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 2197961577435615024610344850285794157394424564745,.leaf 27670117794191577133,.leaf 24807273765728111475559595272102356146465940139348660785,.leaf 27670117231550892041,.split [.leaf 98311,.leaf 27670117815666414639,.leaf 24711492788715004692782682278760720634961976118747436319,.leaf 1099511729233,.leaf 1472919836653270700079583842901987950356447991083,.leaf 1099511728155,.leaf 49039859539923967229437041794077221343973443580018627647,.leaf 36893489831046385251,.leaf 1649267543047,.leaf 2,.leaf 65545,.leaf 2,.leaf 4,.leaf 18590860361297135721,.leaf 4,.leaf 65635],.leaf 1099511727131,.leaf 1472919793097130350630449297465874071164605763975],.split [.leaf 98313,.split [.leaf 98311,.leaf 1649267509273,.leaf 87112293841900473223280106272809512146191,.leaf 1099511729233,.leaf 6,.leaf 6,.leaf 6,.leaf 6,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 1083197571556427956324733717,.leaf 5192297328806990193596850497555499,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 12,.leaf 12,.leaf 14,.leaf 14,.leaf 12,.leaf 12],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 2197961577435615024610344850304240901468134116361,.leaf 27670117794191577133,.leaf 10433499782812040595231601000806020186793218238209249371319219777507631,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 1030047347669839550767759348199345781574339939685419877230776329,.leaf 27670117794191577133,.leaf 36971456413436291922483553884021368899746933345355894835,.leaf 27670117231550892041,.split [.leaf 98311,.leaf 27670117815666414639,.leaf 32108981183489653971958271714152931663753854449405672055963597831129023326078503030613420892737986801767493,.leaf 1099511729233,.leaf 16,.leaf 1099511728155,.leaf 2923003408052506893546794912172908744599501083711,.leaf 36893489831046385251,.leaf 1649267543047,.leaf 2,.leaf 65545,.leaf 2,.leaf 4,.leaf 18590860361297135721,.leaf 65563,.leaf 65635],.leaf 1099511727131,.leaf 311902879907320080116057223],.split [.leaf 98313,.leaf 3659463301878806430159129165470150853856342380827,.leaf 1083197571556427956324733717,.split [.leaf 98311,.leaf 1649267509273,.leaf 130668434313044215297427370506505605453083,.leaf 1099511729233,.leaf 6,.leaf 6,.leaf 6,.leaf 6,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 20,.leaf 20,.leaf 14,.leaf 14,.leaf 20,.leaf 20],.split [.leaf 98313,.leaf 1649267508359,.leaf 12,.leaf 12,.leaf 14,.leaf 14,.leaf 12,.leaf 12],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 22,.leaf 27670117794191577133,.leaf 22,.leaf 0,.leaf 22,.leaf 0,.leaf 22],.split [.leaf 98313,.leaf 22,.leaf 27670117794191577133,.leaf 22,.leaf 27670117231550892041,.leaf 22,.leaf 1099511727131,.leaf 22],.split [.leaf 98313,.leaf 22,.leaf 1083197571556427956324733717,.leaf 22,.leaf 0,.leaf 22,.leaf 0,.leaf 22],.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 20,.leaf 20,.leaf 14,.leaf 14,.leaf 20,.leaf 20],.leaf 24,.leaf 65599,.leaf 24]]

private theorem w34p23check : Rejected w34p23rules [w34p23r3,w34p23r1,w34p23r2,w34p23r6,w34p23r7,w34p23r0] :=
  certify _ _ w34p23tree (by decide +kernel)

theorem w34p23 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p23rules)
    (h3 : f 23 * D.g + (D.c * D.e + (D.a * (1-D.c) + (-1))) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (f 9 * D.g + (D.d * (1-D.a) + (D.a * D.e + (-1))))) = 0)
    (h2 : f 20 * D.c + (f 19 * D.d + (f 17 * (1-D.c) + (D.a * D.g + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 51 * D.g + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h7 : f 61 * D.d + (f 58 * D.g + (f 57 * D.e + (D.c * (1-D.a) + (-1)))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 2 * D.g + (D.a * (1-D.a) + (-1))))) = 0)
    : False := by
  apply w34p23check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mce.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 23)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 17)) D.rep_md (hf 19)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_mg (hf 51)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 57)) D.rep_mg (hf 58)) D.rep_md (hf 61)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_mgL (hf 2)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0

end Letac.Wide
