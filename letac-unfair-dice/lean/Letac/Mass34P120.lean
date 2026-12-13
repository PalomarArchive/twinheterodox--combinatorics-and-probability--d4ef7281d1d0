module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P125

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p120r1 : List Pick := (choose 9 mg [((Quad.plus mcb (Quad.plus mae (Quad.opposite mI))),[])])
def w34p120r2 : List Pick := (choose 17 mt [((Quad.plus mde (Quad.plus mag (Quad.opposite mI))),[])])
def w34p120r3 : List Pick := (choose 26 md (choose 23 mg (choose 22 me [((Quad.plus mat (Quad.opposite mI)),[])])))
def w34p120r4 : List Pick := (choose 34 mc (choose 31 mt (choose 30 mg [((Quad.plus mdb (Quad.opposite mI)),[])])))
def w34p120r6 : List Pick := (choose 53 ma (choose 51 mg (choose 49 mb [((Quad.plus mce (Quad.plus mdt (Quad.opposite mI))),[])])))
def w34p120r7 : List Pick := (choose 75 md (choose 74 ma (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])])))

def w34p120rules : Rules := [[45, 102], [18, 106], [18, 148], [107, 150], [18, 46, 68], [44, 103], [44, 68], [34, 52]]

private def w34p120tree : Tree :=
  .split [.leaf 98313,.split [.split [.leaf 98313,.leaf 465436458998377972418808109,.split [.leaf 98313,.split [.leaf 98313,.leaf 621885047648160116995493714330736975655886898638025285139763245,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.split [.leaf 98313,.leaf 1851192676409340233982762336903802520037380191073104477852603437,.leaf 4,.leaf 4,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 87112293801335649180291645480057213946997,.leaf 464227542690365773430459437,.leaf 8,.leaf 8,.leaf 8],.leaf 1099511727221,.leaf 465436458998377972418808091,.leaf 7808728006890949339656459061889141,.leaf 1099511727203,.leaf 1099511727203],.split [.leaf 98313,.split [.leaf 98313,.leaf 131008719053007067716756721454047687674889,.leaf 7788445603331908320561579679649031,.split [.leaf 10,.leaf 10,.split [.leaf 98313,.leaf 174140470860670194308495556604377421212776386880787093123247810108406963999771,.leaf 4,.leaf 4,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.split [.leaf 98313,.leaf 1649267508359,.leaf 4,.leaf 4,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 10,.leaf 10,.leaf 2,.leaf 2],.leaf 12,.leaf 12,.leaf 12,.leaf 12],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 27670117811371447341,.leaf 4,.leaf 4,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.split [.leaf 98313,.leaf 27670117811371447341,.leaf 4,.leaf 4,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 1099511727129,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 310693954087705438056450093,.leaf 14,.leaf 14,.leaf 14,.leaf 14]]]

private theorem w34p120check : Rejected w34p120rules [w34p120r1,w34p120r2,w34p120r3,w34p120r4,w34p120r6,w34p120r7] :=
  certify _ _ w34p120tree (by decide +kernel)

theorem w34p120 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p120rules)
    (h1 : f 9 * D.g + (D.c * (1-D.a) + (D.a * D.e + (-1))) = 0)
    (h2 : f 17 * (1-D.c) + (D.d * D.e + (D.a * D.g + (-1))) = 0)
    (h3 : f 26 * D.d + (f 23 * D.g + (f 22 * D.e + (D.a * (1-D.c) + (-1)))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 30 * D.g + (D.d * (1-D.a) + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 51 * D.g + (f 49 * (1-D.a) + (D.c * D.e + (D.d * (1-D.c) + (-1))))) = 0)
    (h7 : f 75 * D.d + (f 74 * D.a + (f 70 * (1-D.a) + (D.c * D.g + (-1)))) = 0)
    : False := by
  apply w34p120check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) (by decide) h1
  · exact finish (addChoice ((D.rep_mde.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 22)) D.rep_mg (hf 23)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 30)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mce.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_mg (hf 51)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h7

end Letac.Wide
