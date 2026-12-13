module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P95

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p41r3 : List Pick := (choose 22 me [((Quad.plus mcg (Quad.plus mat (Quad.opposite mI))),[])])
def w34p41r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt [((Quad.plus mae (Quad.opposite mI)),[])])))
def w34p41r2 : List Pick := (choose 20 mc (choose 17 mt (choose 15 me [((Quad.plus mdb (Quad.plus mag (Quad.opposite mI))),[])])))
def w34p41r6 : List Pick := (choose 53 ma (choose 50 me (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])])))
def w34p41r7 : List Pick := (choose 61 md (choose 58 mg (choose 57 me [((Quad.plus mcb (Quad.opposite mI)),[])])))
def w34p41r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL (choose 1 meL [((Quad.plus mabL (Quad.opposite mIL)),[])]))))

def w34p41rules : Rules := [[98, 122], [2, 12, 44], [10, 12, 116], [10, 98], [12, 98], [20, 106], [10, 34, 122], [40, 116], [30, 40, 44], [24, 44], [26, 44]]

private def w34p41tree : Tree :=
  .split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 61395604798192261094466623821983843668592738747598049619,.leaf 3659463216808212103774692558593948002866581049355,.leaf 24711492794423993421912198582900626118923079493015932941,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 27670117811371446353,.leaf 36875676144338039360733071387578896730692912805545348129,.leaf 24807273765728111475559595272097520442899251246498124373,.leaf 27670117231550893065,.leaf 1099511727131,.split [.leaf 98311,.leaf 27670117832846283859,.leaf 24711492788715004692782682278605978139707021176877454623,.leaf 1099511728137,.leaf 414590101238571275335272717163355118580824086413872500748424527,.leaf 1099511728155,.leaf 49039859539923967229437041794082057047540132472869164131,.leaf 36893489831046386239,.leaf 1649267544331,.leaf 2,.leaf 65545,.leaf 2,.leaf 4,.leaf 1099511728155,.leaf 4,.leaf 65599],.leaf 1472919793097130350630449297465729955985119842695],.split [.leaf 98313,.leaf 1649267508245,.split [.leaf 98311,.leaf 1649267509273,.leaf 7829010416494582707452100500067599,.leaf 18446745744451932205,.leaf 6,.leaf 6,.leaf 6,.leaf 6,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 411376176780662786204615597463404123194662700085951268296691315,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 10,.leaf 10,.leaf 10,.leaf 10],.split [.leaf 98313,.split [.leaf 98313,.leaf 27670117811371446353,.leaf 2197961577435615024610344850276642842930132978697,.leaf 37067238121200176196545569110308552953800767022160744785,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 27670117811371446353,.leaf 2921592178179083968232784247972344619678011082674739231006004965069350714810157830249,.leaf 36971456413436291922483594448678580152482792967302615127,.leaf 27670117231550893065,.leaf 1099511727131,.split [.leaf 98311,.leaf 27670117832846283859,.leaf 116696794304567162536078759634445903095611052193641238162157189559591186535507,.leaf 1099511728137,.leaf 12,.leaf 1099511728155,.leaf 49039859545632961062802285019118875345436300639880811917,.leaf 36893489831046386239,.leaf 64563605374675094607,.leaf 2,.leaf 65545,.leaf 2,.leaf 4,.leaf 1099511728155,.leaf 65563,.leaf 65599],.leaf 311902879907320080116057223],.split [.leaf 98313,.leaf 131008729437600937111047235560373812793627,.leaf 218121004984767157203015135915892893880603,.split [.leaf 98311,.leaf 1649267509273,.leaf 130668434313044060554932115551563735471387,.leaf 1099511730221,.leaf 6,.leaf 6,.leaf 6,.leaf 6,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 1099511727239,.split [.leaf 98313,.split [.leaf 98313,.leaf 27670117811371446353,.leaf 14,.leaf 14,.leaf 0,.leaf 0,.leaf 14,.leaf 14],.split [.leaf 98313,.leaf 36779895212996813146709707182818580302789148069731570007,.leaf 14,.leaf 14,.leaf 27670117231550893065,.leaf 1099511727131,.leaf 14,.leaf 14],.split [.leaf 98313,.leaf 1649267508245,.leaf 14,.leaf 14,.leaf 0,.leaf 0,.leaf 14,.leaf 14],.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 16,.leaf 65635,.leaf 16],.leaf 18,.leaf 18,.leaf 20,.leaf 20,.leaf 18,.leaf 18]]

private theorem w34p41check : Rejected w34p41rules [w34p41r3,w34p41r1,w34p41r2,w34p41r6,w34p41r7,w34p41r0] :=
  certify _ _ w34p41tree (by decide +kernel)

theorem w34p41 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p41rules)
    (h3 : f 22 * D.e + (D.c * D.g + (D.a * (1-D.c) + (-1))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (D.a * D.e + (-1)))) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (f 15 * D.e + (D.d * (1-D.a) + (D.a * D.g + (-1))))) = 0)
    (h6 : f 53 * D.a + (f 50 * D.e + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h7 : f 61 * D.d + (f 58 * D.g + (f 57 * D.e + (D.c * (1-D.a) + (-1)))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 1 * D.e + (D.a * (1-D.a) + (-1))))) = 0)
    : False := by
  apply w34p41check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mcg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 22)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 15)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 57)) D.rep_mg (hf 58)) D.rep_md (hf 61)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_meL (hf 1)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0

end Letac.Wide
