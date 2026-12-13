module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P151

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p70r3 : List Pick := (choose 22 me [((Quad.plus mdb (Quad.plus mat (Quad.opposite mI))),[])])
def w34p70r2 : List Pick := (choose 20 mc (choose 17 mt (choose 15 me [((Quad.plus mag (Quad.opposite mI)),[])])))
def w34p70r4 : List Pick := (choose 41 mc (choose 39 ma (choose 35 mb [((Quad.plus mde (Quad.opposite mI)),[])])))
def w34p70r6 : List Pick := (choose 53 ma (choose 50 me (choose 49 mb [((Quad.plus mcg (Quad.plus mdt (Quad.opposite mI))),[])])))
def w34p70r7 : List Pick := (choose 61 md (choose 58 mg (choose 57 me [((Quad.plus mcb (Quad.opposite mI)),[])])))
def w34p70r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt (choose 9 mg [((Quad.plus mae (Quad.opposite mI)),[])]))))
def w34p70r5 : List Pick := (choose 48 mc (choose 46 ma (choose 43 me (choose 42 mb [((Quad.plus mdg (Quad.opposite mI)),[])]))))
def w34p70r8 : List Pick := (choose 68 md (choose 67 ma (choose 65 mg (choose 63 mb [((Quad.plus mce (Quad.opposite mI)),[])]))))

def w34p70rules : Rules := [[24, 44], [26, 114], [70, 122], [30, 78], [44, 82], [34, 122], [34, 134], [34, 136], [18, 92], [96, 116], [26, 100], [34, 106], [44, 78], [30, 134], [30, 136], [40, 130], [44, 134], [44, 136], [18, 20, 96], [40, 116], [18, 106], [20, 106], [44, 100, 106], [30, 40, 100]]

private def w34p70tree : Tree :=
  .split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 10406539832931013675357039371309267050259187852012245937796442482611475,.leaf 464227542690365790610330651,.leaf 411376176589100832178399649932867713085802204715797676755588117,.leaf 0,.leaf 0,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 464227533466993195409836053,.leaf 311902898354064171005545589,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 1467210715214025751360272158152710696923528498203,.leaf 311902879907320067231156251,.leaf 5212579586085997815950086871518235,.leaf 65635,.leaf 1099511728155,.leaf 65671],.leaf 6,.leaf 6,.leaf 8,.leaf 8,.leaf 6,.leaf 6],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 131008724245303928669436565674593324437531,.leaf 5115255819812166389614417269682108790856701055515,.leaf 88133140861533483367300153350624651579931,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.split [.leaf 98313,.leaf 131008724245303928669436565674593324437531,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 85819753976498210789515648106220553089106909804003204635,.leaf 2921592062386994703956658226631449749202554684658187828061015026217719816417439751197,.leaf 73559788176651391896123333648305040484736292047881903423,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 130668436888910077800842620164181824969243,.leaf 122599646957279628460707686710497254349916883851969598509,.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 16,.leaf 16,.leaf 16,.leaf 16],.leaf 7788445608167611887251048055772187,.leaf 1099511730293,.leaf 0,.leaf 0,.leaf 0,.leaf 0,.leaf 20,.leaf 20,.leaf 20,.leaf 20,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 6955667074125747392021066593323123749002425517324064575185798098391081,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 1099511727221,.leaf 22,.leaf 22,.leaf 22,.leaf 22],.leaf 24,.leaf 24,.leaf 8,.leaf 8,.leaf 24,.leaf 24],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 1851192701216614696207790388270037623521739479265601016543055899,.leaf 1649267511413,.leaf 6982626807070137666464445398909320824338262051090531629705369602822163,.leaf 0,.leaf 0,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 464227533466993195409836053,.split [.leaf 98313,.leaf 1649267508267,.leaf 1649267511413,.leaf 232073597656208083094137324850452841744157032213320390172139608534893049487212428925213503878394335399971389609077,.leaf 0,.leaf 0,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 10,.leaf 10,.leaf 10,.leaf 10],.split [.leaf 98313,.split [.leaf 98313,.leaf 7808728161633435803584915419762971,.leaf 1649267511413,.split [.leaf 98313,.split [.leaf 98313,.leaf 24519930903196720870716391350303967117852993862634642197,.leaf 1093097928393170277345817098117868253168779235196953050095274137697036819115117578336035286653746024940423094108006619445280425938558009,.leaf 309485037779692693607255121,.leaf 26,.leaf 26,.leaf 26,.leaf 26,.leaf 28,.leaf 28,.leaf 28,.leaf 28,.leaf 26,.leaf 26,.leaf 26,.leaf 26],.leaf 1649267510293,.leaf 1099511728227,.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 2197961579477309307265472601342893444555729901595,.leaf 18446745757336802403,.leaf 309485038067923653874488677,.leaf 18590860361297137799,.leaf 16,.leaf 16,.leaf 16,.leaf 16],.leaf 0,.leaf 0,.leaf 0,.leaf 0,.leaf 20,.leaf 20,.leaf 20,.leaf 20,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 10379580906669521235801409333714390697575916917252199916760434974233627,.leaf 1649267511413,.split [.leaf 98313,.split [.leaf 98313,.leaf 307679549313475579129442026019686771651245662332483987814672692325597216997733216268767311251369710517461997462434392176378896031739488960988909247553,.leaf 636856501265699426193867232329614769124954159749529200660344394763014154460217,.leaf 309485038428211602589324333,.leaf 26,.leaf 26,.leaf 26,.leaf 26,.leaf 28,.leaf 28,.leaf 28,.leaf 28,.leaf 26,.leaf 26,.leaf 26,.leaf 26],.leaf 1649267510293,.leaf 5846006769826593509982364643150168916595434494509,.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 16,.leaf 16,.leaf 16,.leaf 16],.leaf 0,.leaf 0,.leaf 0,.leaf 0,.leaf 20,.leaf 20,.leaf 20,.leaf 20,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 87792858535177526107191156924941349228661,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 1099511727221,.leaf 22,.leaf 22,.leaf 22,.leaf 22],.leaf 6,.leaf 6,.leaf 8,.leaf 8,.leaf 6,.leaf 6],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 155717781240901133063888160604261576562978576954938796428338044714895364093362849200163434069185866763696559166485,.leaf 464227542690365790610330651,.split [.leaf 98313,.leaf 1649267510293,.split [.leaf 98313,.leaf 130668434211632155189910822241027357741077,.leaf 30,.leaf 30,.leaf 32,.leaf 32,.leaf 30,.leaf 30,.leaf 34,.leaf 34,.leaf 30,.leaf 30,.leaf 32,.leaf 32,.leaf 30,.leaf 30],.leaf 1099511728227,.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 36,.leaf 36,.leaf 36,.leaf 36,.leaf 16,.leaf 16,.leaf 16,.leaf 16],.leaf 0,.leaf 0,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 38,.leaf 38,.leaf 4,.leaf 4,.leaf 38,.leaf 38],.split [.leaf 98313,.split [.leaf 98313,.leaf 17308286173293922982350920291966208209213865084696646855654707763942683,.leaf 464227533755224129907298331,.leaf 620278122246988625239646285701421473577770610120686024395953429,.leaf 0,.leaf 0,.leaf 0,.leaf 0,.leaf 20,.leaf 20,.leaf 20,.leaf 20,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 38,.leaf 38,.leaf 4,.leaf 4,.leaf 38,.leaf 38],.leaf 1099511727221,.split [.leaf 98313,.split [.leaf 98313,.leaf 40,.leaf 42,.leaf 40,.leaf 0,.leaf 40,.leaf 42,.leaf 40,.leaf 2,.leaf 40,.leaf 42,.leaf 40,.leaf 0,.leaf 40,.leaf 42,.leaf 40],.leaf 38,.leaf 38,.leaf 4,.leaf 4,.leaf 38,.leaf 38],.leaf 65635,.leaf 44,.leaf 44],.leaf 24,.leaf 24,.leaf 8,.leaf 8,.leaf 24,.leaf 24],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 1649267510353,.leaf 38,.leaf 38,.leaf 4,.leaf 4,.leaf 38,.leaf 38],.leaf 46,.leaf 46,.split [.leaf 98313,.leaf 1649267510353,.leaf 38,.leaf 38,.leaf 4,.leaf 4,.leaf 38,.leaf 38],.leaf 65635,.leaf 46,.leaf 46],.leaf 6,.leaf 6,.leaf 8,.leaf 8,.leaf 6,.leaf 6],.leaf 65617,.leaf 65653]]

private theorem w34p70check : Rejected w34p70rules [w34p70r3,w34p70r2,w34p70r4,w34p70r6,w34p70r7,w34p70r1,w34p70r5,w34p70r8] :=
  certify _ _ w34p70tree (by decide +kernel)

theorem w34p70 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p70rules)
    (h3 : f 22 * D.e + (D.d * (1-D.a) + (D.a * (1-D.c) + (-1))) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (f 15 * D.e + (D.a * D.g + (-1)))) = 0)
    (h4 : f 41 * D.c + (f 39 * D.a + (f 35 * (1-D.a) + (D.d * D.e + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 50 * D.e + (f 49 * (1-D.a) + (D.c * D.g + (D.d * (1-D.c) + (-1))))) = 0)
    (h7 : f 61 * D.d + (f 58 * D.g + (f 57 * D.e + (D.c * (1-D.a) + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1))))) = 0)
    (h5 : f 48 * D.c + (f 46 * D.a + (f 43 * D.e + (f 42 * (1-D.a) + (D.d * D.g + (-1))))) = 0)
    (h8 : f 68 * D.d + (f 67 * D.a + (f 65 * D.g + (f 63 * (1-D.a) + (D.c * D.e + (-1))))) = 0)
    : False := by
  apply w34p70check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mdb.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 22)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 15)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mde.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 35)) D.rep_ma (hf 39)) D.rep_mc (hf 41)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 57)) D.rep_mg (hf 58)) D.rep_md (hf 61)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mdg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 42)) D.rep_me (hf 43)) D.rep_ma (hf 46)) D.rep_mc (hf 48)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_mg (hf 65)) D.rep_ma (hf 67)) D.rep_md (hf 68)) (by decide) h8

end Letac.Wide
