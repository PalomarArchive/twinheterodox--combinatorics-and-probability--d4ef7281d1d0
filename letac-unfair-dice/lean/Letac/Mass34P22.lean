module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P174

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p22r3 : List Pick := [((Quad.plus mdg (Quad.plus mat (Quad.opposite mI))),[])]
def w34p22r6 : List Pick := (choose 61 md [((Quad.plus mcb (Quad.opposite mI)),[])])
def w34p22r1 : List Pick := (choose 13 mc (choose 10 mt (choose 9 mg [((Quad.plus mdb (Quad.plus mae (Quad.opposite mI))),[])])))
def w34p22r5 : List Pick := (choose 53 ma (choose 51 mg (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])])))
def w34p22r7 : List Pick := (choose 67 ma (choose 65 mg (choose 63 mb [((Quad.plus mce (Quad.opposite mI)),[])])))
def w34p22r2 : List Pick := (choose 20 mc (choose 19 md (choose 17 mt (choose 15 me [((Quad.plus mag (Quad.opposite mI)),[])]))))

def w34p22rules : Rules := [[98, 122], [102, 122], [20, 106], [26, 126], [34, 106], [38, 130], [40, 130]]

private def w34p22tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.leaf 2,.leaf 0,.split [.leaf 98313,.leaf 7808728161633426868443847422283857,.leaf 5115255906584154499256524272708086103916176117785,.leaf 5192297172855560183886172800520309,.leaf 131008719053007221250327021486047183933521,.leaf 65581,.leaf 1099511730293,.leaf 65653],.leaf 0,.leaf 2,.leaf 0],.split [.leaf 98313,.leaf 0,.leaf 2,.leaf 0,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 1099511728245,.split [.leaf 98313,.leaf 0,.leaf 2,.leaf 0,.split [.leaf 98313,.leaf 6,.split [.leaf 98313,.leaf 465436459646895803364118539,.leaf 8,.leaf 8,.leaf 10,.leaf 10,.leaf 8,.leaf 8,.leaf 12,.leaf 12,.leaf 8,.leaf 8,.leaf 10,.leaf 10,.leaf 8,.leaf 8],.leaf 6,.leaf 1028440373420369748072554607141896177222394336129639287032483865,.leaf 6,.leaf 1099511730293,.leaf 6],.leaf 0,.leaf 2,.leaf 0],.split [.leaf 98313,.leaf 0,.leaf 2,.leaf 0,.leaf 310693954375935831388032117,.leaf 0,.leaf 2,.leaf 0],.leaf 65599,.leaf 65671]]]

private theorem w34p22check : Rejected w34p22rules [w34p22r3,w34p22r6,w34p22r1,w34p22r5,w34p22r7,w34p22r2] :=
  certify _ _ w34p22tree (by decide +kernel)

theorem w34p22 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p22rules)
    (h3 : D.d * D.g + (D.a * (1-D.c) + (-1)) = 0)
    (h6 : f 61 * D.d + (D.c * (1-D.a) + (-1)) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (f 9 * D.g + (D.d * (1-D.a) + (D.a * D.e + (-1))))) = 0)
    (h5 : f 53 * D.a + (f 51 * D.g + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h7 : f 67 * D.a + (f 65 * D.g + (f 63 * (1-D.a) + (D.c * D.e + (-1)))) = 0)
    (h2 : f 20 * D.c + (f 19 * D.d + (f 17 * (1-D.c) + (f 15 * D.e + (D.a * D.g + (-1))))) = 0)
    : False := by
  apply w34p22check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mdg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) (by decide) h3
  · exact finish (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_md (hf 61)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_mg (hf 51)) D.rep_ma (hf 53)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_mg (hf 65)) D.rep_ma (hf 67)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 15)) D.rep_mt (hf 17)) D.rep_md (hf 19)) D.rep_mc (hf 20)) (by decide) h2

end Letac.Wide
