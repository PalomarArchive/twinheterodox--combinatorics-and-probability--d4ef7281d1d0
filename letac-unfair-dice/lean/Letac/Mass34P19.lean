module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P165

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p19r2 : List Pick := (choose 19 md (choose 15 me [((Quad.plus mcb (Quad.plus mag (Quad.opposite mI))),[])]))
def w34p19r5 : List Pick := (choose 46 ma (choose 42 mb [((Quad.plus mce (Quad.plus mdg (Quad.opposite mI))),[])]))
def w34p19r1 : List Pick := (choose 13 mc (choose 10 mt (choose 9 mg [((Quad.plus mdb (Quad.plus mae (Quad.opposite mI))),[])])))
def w34p19r3 : List Pick := (choose 26 md (choose 23 mg (choose 22 me [((Quad.plus mat (Quad.opposite mI)),[])])))
def w34p19r6 : List Pick := (choose 53 ma (choose 51 mg (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])])))
def w34p19r7 : List Pick := (choose 75 md (choose 74 ma (choose 71 me (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])]))))
def w34p19r8 : List Pick := (choose 82 mdH (choose 81 maH (choose 78 meH (choose 77 mbH [((Quad.plus mctH (Quad.opposite mIH)),[])]))))

def w34p19rules : Rules := [[46, 148], [20, 106], [20, 52], [26, 30], [18, 148], [18, 150], [30, 106], [52, 84], [20, 162], [20, 164], [102, 150], [30, 92], [18, 38], [38, 98], [38, 102], [38, 84], [44, 92], [46, 92], [26, 140], [26, 142]]

private def w34p19tree : Tree :=
  .split [.leaf 98313,.split [.split [.leaf 98313,.leaf 5192297328807017863712952471849553,.split [.leaf 98313,.leaf 7788445764119042617537661837053009,.split [.leaf 98313,.split [.leaf 98313,.leaf 32974522796095048372677304062950402533133072628904558774434161271715509296258700931099628881,.leaf 27670117794191578121,.leaf 232488817975292242304001612831627481991367488693932656689421415492585473021009,.leaf 0,.leaf 0,.leaf 0,.leaf 0,.leaf 412983101894491369757059142378161458894160067019270180355249215,.leaf 18446745740157030427,.leaf 1099511795739,.leaf 1099511730239,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 87792858596024758544932706296973945279003,.leaf 5192297327598092620559105665339675,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 1099511728245,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 309485037851750815926126709,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 2197961664547901037500235956145473428874850276451,.leaf 465436468221749541122151433,.leaf 130624938789378940808557710245611233614618110072297715080920934039204173610687191514150442071,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 2203670524990578143480936721321734808180805963091,.split [.leaf 98313,.leaf 1649267508317,.leaf 8038259137689812055792152226626419884760500474889,.leaf 3908103667116424322107474931566734146687860473952135097791340107505659428979855201361,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 12,.leaf 12,.leaf 12,.leaf 12],.split [.leaf 98313,.leaf 2203670524990578143480781978825615162119070781777,.leaf 24807273771437100885253885982777608735443501659417841927,.leaf 10384594495617902256204995576795675,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.split [.leaf 98313,.split [.leaf 98313,.leaf 414590052198714698377649616554473353748799509910607896974038537,.leaf 7808728471118445769045172220400721,.leaf 49231425096323622264797722937129951188941072115043832949,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 27670117227255926793,.split [.leaf 98313,.leaf 1649267508317,.leaf 18173039477561910904153427706713693,.leaf 87112293841900306391507559909666945340423,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 14,.leaf 14,.leaf 14,.leaf 14],.split [.leaf 98313,.leaf 17281327664836212189355781613465682043838722553803188002918942078405713,.split [.leaf 98313,.leaf 10406540441960520285330969633810469416580974829282418343200173922029871,.split [.leaf 98313,.split [.leaf 98307,.leaf 105500937717527081797989773007146296038769156393238691304742538024869842838826667017549241662465639876762121,.leaf 7788445759283339122906904190326799,.leaf 82601789372393653763070538275909726106495009170743177570966826508939454001348949576424462829275158451492909,.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 16,.leaf 16,.leaf 16,.leaf 16],.leaf 27670117794191578121,.split [.leaf 98307,.leaf 2264175986340102692114375963205486306454136857918368105128761485,.leaf 23365336487212475784345402982076441,.leaf 36779894465119023870198564112506031039286388379843926815,.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 16,.leaf 16,.leaf 16,.leaf 16],.leaf 0,.leaf 0,.leaf 0,.leaf 0,.leaf 20,.leaf 20,.leaf 20,.leaf 20,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 309485037779693256247939605,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.split [.leaf 98313,.split [.leaf 98313,.leaf 130668439505341073832255287267949317035619,.leaf 7808728471118445769045172220400721,.leaf 414590064458679025304889450443403491285908597677807961972577397,.leaf 0,.leaf 0,.leaf 0,.leaf 0,.leaf 1950257616274126717623737808557162426600966604016819028757402199952181227328783881735,.leaf 1099511727203,.leaf 24519930880360754384597323479159087188404501504170497129,.leaf 1099511727239,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 27670117227255926793,.split [.leaf 98313,.leaf 1649267508317,.leaf 9499760775701279707838017426696004020426827174493,.leaf 49270811578105383628012471433012833562364480656308739150860911719238815262970925623739192401,.leaf 0,.leaf 0,.leaf 0,.leaf 0,.leaf 20,.leaf 20,.leaf 20,.leaf 20,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 4,.leaf 4,.leaf 4,.leaf 4],.split [.leaf 98313,.leaf 10433499978858505940070521313556766225252043407269206668117465115003985,.leaf 776130422309456529661725063,.split [.leaf 98313,.leaf 2203670568206438823569610088975215319169865158775,.leaf 1649267509293,.split [.leaf 98313,.leaf 1649267508317,.leaf 465436468221749493877511267,.leaf 24236992879734641320136561640096149369732739780010657647562730917631103,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 22,.leaf 22],.split [.split [.leaf 98313,.leaf 24,.split [.leaf 98313,.split [.leaf 98313,.leaf 26,.leaf 28,.leaf 26,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 27670117794191576091,.leaf 1099511728245,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 24,.leaf 5253144396830820491554253520832539,.leaf 24,.leaf 65599,.leaf 24],.leaf 30,.split [.leaf 98313,.leaf 24,.split [.leaf 98313,.leaf 32,.leaf 34,.leaf 32,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 24,.split [.leaf 98313,.leaf 32,.leaf 34,.leaf 32,.split [.leaf 98313,.leaf 26,.leaf 28,.leaf 26,.split [.leaf 98313,.leaf 36,.leaf 38,.leaf 36,.leaf 5115255819471871163644552151001953277605635561003,.leaf 36,.leaf 38,.leaf 36,.leaf 1649267512327,.leaf 36,.leaf 38,.leaf 36,.leaf 1099511727203,.leaf 36,.leaf 38,.leaf 36],.leaf 26,.leaf 28,.leaf 26],.leaf 32,.leaf 34,.leaf 32],.leaf 24,.leaf 65599,.leaf 24],.leaf 30],.split [.leaf 1649267508287,.leaf 30,.leaf 22,.leaf 22]]

private theorem w34p19check : Rejected w34p19rules [w34p19r2,w34p19r5,w34p19r1,w34p19r3,w34p19r6,w34p19r7,w34p19r8] :=
  certify _ _ w34p19tree (by decide +kernel)

theorem w34p19 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p19rules)
    (h2 : f 19 * D.d + (f 15 * D.e + (D.c * (1-D.a) + (D.a * D.g + (-1)))) = 0)
    (h5 : f 46 * D.a + (f 42 * (1-D.a) + (D.c * D.e + (D.d * D.g + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (f 9 * D.g + (D.d * (1-D.a) + (D.a * D.e + (-1))))) = 0)
    (h3 : f 26 * D.d + (f 23 * D.g + (f 22 * D.e + (D.a * (1-D.c) + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 51 * D.g + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h7 : f 75 * D.d + (f 74 * D.a + (f 71 * D.e + (f 70 * (1-D.a) + (D.c * D.g + (-1))))) = 0)
    (h8 : f 82 * D.d + (f 81 * D.a + (f 78 * D.e + (f 77 * (1-D.a) + (D.c * (1-D.c) + (-1))))) = 0)
    : False := by
  apply w34p19check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice (addChoice ((D.rep_mcb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 15)) D.rep_md (hf 19)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 42)) D.rep_ma (hf 46)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 22)) D.rep_mg (hf 23)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_mg (hf 51)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_me (hf 71)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 77)) D.rep_meH (hf 78)) D.rep_maH (hf 81)) D.rep_mdH (hf 82)) (by decide) h8

end Letac.Wide
