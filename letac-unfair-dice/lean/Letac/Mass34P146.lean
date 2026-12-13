module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P104

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p146r2 : List Pick := [((Quad.plus mcb (Quad.plus mde (Quad.plus mag (Quad.opposite mI)))),[])]
def w34p146r3 : List Pick := (choose 22 me [((Quad.plus mdg (Quad.plus mat (Quad.opposite mI))),[])])
def w34p146r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt [((Quad.plus mae (Quad.opposite mI)),[])])))
def w34p146r6 : List Pick := (choose 68 md (choose 67 ma (choose 63 mb [((Quad.plus mce (Quad.opposite mI)),[])])))
def w34p146r7 : List Pick := (choose 75 md (choose 74 ma (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])])))
def w34p146r4 : List Pick := (choose 34 mc (choose 31 mt (choose 30 mg (choose 29 me [((Quad.plus mdb (Quad.opposite mI)),[])]))))
def w34p146r5 : List Pick := (choose 53 ma (choose 51 mg (choose 50 me (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])]))))

def w34p146rules : Rules := [[134, 151], [58, 134], [60, 134], [62, 134], [68, 140], [20, 136, 148], [135, 150], [24, 58], [24, 136, 140], [60, 136], [62, 148], [24, 98], [24, 100], [45, 102], [68, 126], [26, 140], [58, 136], [26, 126, 136], [24, 26, 126], [24, 44], [26, 44]]

private def w34p146tree : Tree :=
  .split [.split [.split [.leaf 98313,.split [.leaf 98313,.leaf 7808728161633435803586568982170889,.split [.leaf 0,.leaf 0,.leaf 0,.leaf 0,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 2,.leaf 6,.leaf 2,.leaf 4,.leaf 2,.leaf 406176982916091205271384398564484584402154998738623179200735457512740335457361,.leaf 2,.leaf 4,.leaf 2,.leaf 6,.leaf 2,.leaf 4,.leaf 2],.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 2,.leaf 6,.leaf 2,.leaf 4,.leaf 2,.leaf 8,.leaf 2,.leaf 4,.leaf 2,.leaf 6,.leaf 2,.leaf 4,.leaf 2],.leaf 1099511729179,.leaf 65635],.leaf 65581,.split [.leaf 98313,.leaf 131008719053007070134590706574437487022345,.leaf 10,.leaf 10,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.split [.leaf 98313,.leaf 131008729437600937111047091446293838662719,.leaf 10,.leaf 10,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 18446745765926766655,.leaf 65599],.split [.leaf 98313,.split [.leaf 98313,.leaf 2203670524650295918536864274503817215432703677015,.leaf 7829010576072791473043886684836433,.leaf 309485037779693264837905489,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.split [.leaf 0,.leaf 0,.leaf 0,.leaf 0,.split [.leaf 98313,.leaf 14,.leaf 4,.leaf 14,.leaf 6,.leaf 14,.leaf 4,.leaf 14,.leaf 20759161197882101581635914957474303375578636413839760197418518910800977,.leaf 14,.leaf 4,.leaf 14,.leaf 6,.leaf 14,.leaf 4,.leaf 14],.split [.leaf 98313,.leaf 14,.leaf 4,.leaf 14,.leaf 6,.leaf 14,.leaf 4,.leaf 14,.leaf 8,.leaf 14,.leaf 4,.leaf 14,.leaf 6,.leaf 14,.leaf 4,.leaf 14],.leaf 1099511729179,.leaf 65635],.leaf 65581,.split [.leaf 98313,.leaf 16,.split [.leaf 98313,.leaf 14,.leaf 18,.leaf 14,.leaf 20,.leaf 14,.leaf 18,.leaf 14,.split [.leaf 98313,.leaf 22,.leaf 24,.leaf 22,.leaf 26,.leaf 26,.leaf 26,.leaf 26,.leaf 1649267541001,.leaf 22,.leaf 24,.leaf 22,.leaf 26,.leaf 26,.leaf 26,.leaf 26],.leaf 14,.leaf 18,.leaf 14,.leaf 20,.leaf 14,.leaf 18,.leaf 14],.leaf 16,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.split [.leaf 98313,.leaf 304893006075152803225672899406925716885531,.split [.leaf 98313,.leaf 14,.leaf 18,.leaf 14,.leaf 20,.leaf 14,.leaf 18,.leaf 14,.leaf 28,.leaf 14,.leaf 18,.leaf 14,.leaf 20,.leaf 14,.leaf 18,.leaf 14],.leaf 18446745198991086179,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 18446745765926766655,.leaf 65599],.leaf 18446745194696180799,.split [.leaf 98313,.leaf 37067241009949723673846144844975832498542287144001604689,.split [.leaf 0,.leaf 0,.leaf 0,.leaf 0,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 2,.leaf 6,.leaf 2,.leaf 4,.leaf 2,.leaf 416197039378622163923268770306979659031387598123873526792524881,.leaf 2,.leaf 4,.leaf 2,.leaf 6,.leaf 2,.leaf 4,.leaf 2],.leaf 30,.leaf 1099511729179,.leaf 30],.leaf 10384594186132901658230301554477099,.split [.leaf 98313,.leaf 30,.split [.leaf 98313,.leaf 32,.leaf 18,.leaf 32,.leaf 20,.leaf 32,.leaf 18,.leaf 32,.leaf 175045086259137707656290889005546164397007335176878925696496395416207026623771,.leaf 32,.leaf 18,.leaf 32,.leaf 20,.leaf 32,.leaf 18,.leaf 32],.leaf 30,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 34,.leaf 18446745765926766655,.leaf 34],.leaf 309485028628378779071383853,.split [.leaf 98313,.leaf 131008729437601556081196005462308584262683,.split [.leaf 0,.leaf 0,.leaf 0,.leaf 0,.leaf 131008719053007224877086249758643112218669,.leaf 30,.leaf 1099511729179,.leaf 30],.leaf 65581,.leaf 27742174821293853723,.leaf 36,.leaf 18446745765926766655,.leaf 36],.leaf 65599],.split [.leaf 98313,.leaf 27670117227255924781,.leaf 38,.leaf 38,.leaf 40,.leaf 40,.leaf 38,.leaf 38]]]

private theorem w34p146check : Rejected w34p146rules [w34p146r2,w34p146r3,w34p146r1,w34p146r6,w34p146r7,w34p146r4,w34p146r5] :=
  certify _ _ w34p146tree (by decide +kernel)

theorem w34p146 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p146rules)
    (h2 : D.c * (1-D.a) + (D.d * D.e + (D.a * D.g + (-1))) = 0)
    (h3 : f 22 * D.e + (D.d * D.g + (D.a * (1-D.c) + (-1))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (D.a * D.e + (-1)))) = 0)
    (h6 : f 68 * D.d + (f 67 * D.a + (f 63 * (1-D.a) + (D.c * D.e + (-1)))) = 0)
    (h7 : f 75 * D.d + (f 74 * D.a + (f 70 * (1-D.a) + (D.c * D.g + (-1)))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 30 * D.g + (f 29 * D.e + (D.d * (1-D.a) + (-1))))) = 0)
    (h5 : f 53 * D.a + (f 51 * D.g + (f 50 * D.e + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1))))) = 0)
    : False := by
  apply w34p146check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mcb.add (D.rep_mde.add (D.rep_mag.add D.rep_mI.neg))).init (f := literal f)) (by decide) h2
  · exact finish (addChoice ((D.rep_mdg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 22)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_ma (hf 67)) D.rep_md (hf 68)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mg (hf 30)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_mg (hf 51)) D.rep_ma (hf 53)) (by decide) h5

end Letac.Wide
