module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P26

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p57r2 : List Pick := (choose 19 md [((Quad.plus mcb (Quad.plus mag (Quad.opposite mI))),[])])
def w34p57r3 : List Pick := (choose 26 md [((Quad.plus mce (Quad.plus mat (Quad.opposite mI))),[])])
def w34p57r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL (choose 2 mgL [((Quad.plus mabL (Quad.opposite mIL)),[])]))))
def w34p57r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt (choose 9 mg [((Quad.plus mae (Quad.opposite mI)),[])]))))
def w34p57r4 : List Pick := (choose 34 mc (choose 31 mt (choose 30 mg (choose 29 me [((Quad.plus mdb (Quad.opposite mI)),[])]))))
def w34p57r5 : List Pick := (choose 41 mc (choose 38 mt (choose 37 mg (choose 35 mb [((Quad.plus mde (Quad.opposite mI)),[])]))))
def w34p57r6 : List Pick := (choose 46 ma (choose 45 mt (choose 43 me (choose 42 mb [((Quad.plus mdg (Quad.opposite mI)),[])]))))

def w34p57rules : Rules := [[4, 21], [52, 58], [38, 60], [52, 62], [4, 24, 52], [5, 20], [24, 58], [4, 6, 38, 52], [4, 10, 38], [6, 10, 52], [38, 70], [38, 74], [61, 76], [12, 84], [52, 86], [59, 90], [18, 92], [18, 24, 38], [26, 86], [4, 18, 38, 52]]

private def w34p57tree : Tree :=
  .split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98311,.split [.leaf 0,.leaf 0,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 4,.leaf 6,.leaf 2,.leaf 4,.leaf 4,.leaf 1649267541001,.leaf 2,.leaf 4,.leaf 4,.leaf 6,.leaf 2,.leaf 4,.leaf 4],.leaf 3670881153432595056576008209733501004722141793417,.leaf 0,.leaf 0,.leaf 8,.leaf 8,.leaf 0,.leaf 0,.leaf 65581,.leaf 65653,.leaf 0,.leaf 0,.leaf 8,.leaf 8],.split [.leaf 98313,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 4,.leaf 6,.leaf 2,.leaf 4,.leaf 4,.leaf 1392682609047891326047227913,.leaf 2,.leaf 4,.leaf 4,.leaf 6,.leaf 2,.leaf 4,.leaf 4],.leaf 10,.leaf 10,.leaf 1649267509251,.leaf 5212579737201725628066154143648815,.leaf 10,.leaf 10,.leaf 1649267540999,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 4,.leaf 6,.leaf 2,.leaf 4,.leaf 4,.leaf 1649267542023,.leaf 2,.leaf 4,.leaf 4,.leaf 6,.leaf 2,.leaf 4,.leaf 4],.leaf 10,.leaf 10,.split [.leaf 98313,.leaf 12,.leaf 4,.leaf 12,.leaf 6,.leaf 12,.leaf 4,.leaf 12,.leaf 1649267508287,.leaf 12,.leaf 4,.leaf 12,.leaf 6,.leaf 12,.leaf 4,.leaf 12],.leaf 1099511729269,.leaf 10,.leaf 10],.leaf 14,.leaf 464227542762422800532703571,.leaf 16,.leaf 18,.leaf 16,.split [.leaf 98313,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 4,.leaf 6,.leaf 2,.leaf 4,.leaf 4,.split [.leaf 98313,.leaf 20,.leaf 22,.leaf 20,.leaf 24,.leaf 24,.leaf 24,.leaf 24,.split [.leaf 98313,.leaf 26,.leaf 28,.leaf 26,.leaf 30,.leaf 30,.leaf 30,.leaf 30,.leaf 32,.leaf 26,.leaf 32,.leaf 26,.leaf 30,.leaf 30,.leaf 30,.leaf 30],.leaf 20,.leaf 22,.leaf 20,.leaf 24,.leaf 24,.leaf 24,.leaf 24],.leaf 2,.leaf 4,.leaf 4,.leaf 6,.leaf 2,.leaf 4,.leaf 4],.leaf 10,.leaf 10,.leaf 18173039321610489397237205807794179,.leaf 34,.leaf 10,.leaf 10,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 4,.leaf 6,.leaf 2,.leaf 4,.leaf 4,.split [.leaf 98313,.leaf 20,.leaf 22,.leaf 20,.leaf 24,.leaf 24,.leaf 24,.leaf 24,.split [.leaf 98313,.leaf 26,.leaf 36,.leaf 26,.leaf 30,.leaf 30,.leaf 30,.leaf 30,.leaf 131008719215266199474854149037785069197387,.leaf 26,.leaf 36,.leaf 26,.leaf 30,.leaf 30,.leaf 30,.leaf 30],.leaf 20,.leaf 22,.leaf 20,.leaf 24,.leaf 24,.leaf 24,.leaf 24],.leaf 2,.leaf 4,.leaf 4,.leaf 6,.leaf 2,.leaf 4,.leaf 4],.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 4,.leaf 6,.leaf 2,.leaf 4,.leaf 4,.split [.leaf 98313,.leaf 20,.leaf 22,.leaf 20,.leaf 24,.leaf 24,.leaf 24,.leaf 24,.split [.leaf 98313,.leaf 26,.leaf 36,.leaf 26,.leaf 30,.leaf 30,.leaf 30,.leaf 30,.leaf 32,.leaf 26,.leaf 32,.leaf 26,.leaf 30,.leaf 30,.leaf 30,.leaf 30],.leaf 20,.leaf 22,.leaf 20,.leaf 24,.leaf 24,.leaf 24,.leaf 24],.leaf 2,.leaf 4,.leaf 4,.leaf 6,.leaf 2,.leaf 4,.leaf 4],.leaf 10,.leaf 10,.leaf 5232861987227168893186800795879489,.leaf 34,.leaf 10,.leaf 10],.split [.leaf 0,.leaf 0,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 4,.leaf 6,.leaf 2,.leaf 4,.leaf 4,.leaf 1649267541001,.leaf 2,.leaf 4,.leaf 4,.leaf 6,.leaf 2,.leaf 4,.leaf 4],.leaf 38,.leaf 0,.leaf 0,.leaf 8,.leaf 8,.leaf 0,.leaf 0,.leaf 65581,.leaf 65653,.leaf 0,.leaf 0,.leaf 8,.leaf 8],.leaf 65545,.leaf 14,.split [.leaf 98313,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 4,.leaf 6,.leaf 2,.leaf 4,.leaf 4,.leaf 7808728161633426796386193254713353,.leaf 2,.leaf 4,.leaf 4,.leaf 6,.leaf 2,.leaf 4,.leaf 4],.leaf 10,.leaf 10,.leaf 1649267509251,.leaf 34,.leaf 10,.leaf 10,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 4,.leaf 6,.leaf 2,.leaf 4,.leaf 4,.leaf 7808728161633426796386193254713347,.leaf 2,.leaf 4,.leaf 4,.leaf 6,.leaf 2,.leaf 4,.leaf 4],.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 4,.leaf 6,.leaf 2,.leaf 4,.leaf 4,.leaf 774921478043095632049145993,.leaf 2,.leaf 4,.leaf 4,.leaf 6,.leaf 2,.leaf 4,.leaf 4],.leaf 10,.leaf 10,.split [.leaf 98313,.leaf 12,.leaf 4,.leaf 12,.leaf 6,.leaf 12,.leaf 4,.leaf 12,.leaf 1649267508287,.leaf 12,.leaf 4,.leaf 12,.leaf 6,.leaf 12,.leaf 4,.leaf 12],.leaf 34,.leaf 10,.leaf 10],.leaf 16,.leaf 18,.leaf 16]]]

private theorem w34p57check : Rejected w34p57rules [w34p57r2,w34p57r3,w34p57r0,w34p57r1,w34p57r4,w34p57r5,w34p57r6] :=
  certify _ _ w34p57tree (by decide +kernel)

theorem w34p57 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p57rules)
    (h2 : f 19 * D.d + (D.c * (1-D.a) + (D.a * D.g + (-1))) = 0)
    (h3 : f 26 * D.d + (D.c * D.e + (D.a * (1-D.c) + (-1))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 2 * D.g + (D.a * (1-D.a) + (-1))))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1))))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 30 * D.g + (f 29 * D.e + (D.d * (1-D.a) + (-1))))) = 0)
    (h5 : f 41 * D.c + (f 38 * (1-D.c) + (f 37 * D.g + (f 35 * (1-D.a) + (D.d * D.e + (-1))))) = 0)
    (h6 : f 46 * D.a + (f 45 * (1-D.c) + (f 43 * D.e + (f 42 * (1-D.a) + (D.d * D.g + (-1))))) = 0)
    : False := by
  apply w34p57check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 19)) (by decide) h2
  · exact finish (addChoice ((D.rep_mce.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_mgL (hf 2)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mg (hf 30)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mde.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 35)) D.rep_mg (hf 37)) D.rep_mt (hf 38)) D.rep_mc (hf 41)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mdg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 42)) D.rep_me (hf 43)) D.rep_mt (hf 45)) D.rep_ma (hf 46)) (by decide) h6

end Letac.Wide
