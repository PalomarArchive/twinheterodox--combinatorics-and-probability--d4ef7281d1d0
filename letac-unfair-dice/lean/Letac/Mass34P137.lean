module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P111

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p137r3 : List Pick := (choose 22 me [((Quad.plus mdg (Quad.plus mat (Quad.opposite mI))),[])])
def w34p137r5 : List Pick := (choose 50 me [((Quad.plus mcb (Quad.plus mdt (Quad.opposite mI))),[])])
def w34p137r2 : List Pick := (choose 20 mc (choose 17 mt (choose 15 me [((Quad.plus mdb (Quad.plus mag (Quad.opposite mI))),[])])))
def w34p137r4 : List Pick := (choose 41 mc (choose 39 ma (choose 38 mt [((Quad.plus mde (Quad.opposite mI)),[])])))
def w34p137r7 : List Pick := (choose 74 ma (choose 71 me (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])])))
def w34p137r0 : List Pick := (choose 6 mcL (choose 3 mtL (choose 2 mgL (choose 1 meL [((Quad.plus mabL (Quad.opposite mIL)),[])]))))
def w34p137r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt (choose 9 mg [((Quad.plus mae (Quad.opposite mI)),[])]))))

def w34p137rules : Rules := [[4, 35], [19, 76], [24, 30], [26, 100], [12, 140], [76, 148], [30, 78], [82, 100], [40, 140], [78, 100], [30, 40, 100], [44, 82], [5, 34], [24, 44], [34, 148], [34, 78], [44, 78]]

private def w34p137tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 7788445756865478476478416869756973,.leaf 27670117244435795995,.split [.leaf 98311,.leaf 27670117227255928399,.leaf 0,.leaf 0,.split [.leaf 2,.leaf 2192252590407894888739190149159656184945639004699,.leaf 2,.leaf 1099511732341,.leaf 2,.leaf 4,.leaf 2,.leaf 4,.leaf 2,.leaf 6,.leaf 2,.leaf 6,.leaf 2,.leaf 4,.leaf 2,.leaf 4],.leaf 309485038067923121298576429,.leaf 0,.leaf 0,.leaf 8,.leaf 8,.leaf 0,.leaf 0,.leaf 8,.leaf 8,.leaf 0,.leaf 0],.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 12,.leaf 12,.leaf 14,.leaf 14,.leaf 12,.leaf 12],.leaf 1099511728153,.leaf 1099511728191,.split [.leaf 98313,.split [.leaf 98313,.leaf 16,.leaf 7788445609376528771723488246468633,.leaf 16,.leaf 10,.leaf 16,.leaf 10,.leaf 16],.leaf 18,.leaf 18,.leaf 14,.leaf 14,.leaf 18,.leaf 18],.leaf 20,.leaf 65635,.leaf 20]],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98311,.leaf 257459263311069516896004864748130083396965463156945261669,.leaf 0,.leaf 0,.leaf 1649267541003,.leaf 18446745744451930157,.leaf 0,.leaf 0,.leaf 8,.leaf 8,.leaf 0,.leaf 0,.leaf 8,.leaf 8,.leaf 0,.leaf 0],.leaf 5115255863368296374751001573334530187700597756003,.split [.leaf 98311,.leaf 1649267508303,.leaf 0,.leaf 0,.split [.leaf 2,.leaf 12980742615400306105010021300574217,.leaf 2,.leaf 174224584925392597201387200072071566694479,.leaf 2,.leaf 4,.leaf 2,.leaf 4,.leaf 2,.leaf 6,.leaf 2,.leaf 6,.leaf 2,.leaf 4,.leaf 2,.leaf 4],.leaf 1099511728173,.leaf 0,.leaf 0,.leaf 8,.leaf 8,.leaf 0,.leaf 0,.leaf 8,.leaf 8,.leaf 0,.leaf 0],.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 12,.leaf 12,.leaf 22,.leaf 22,.leaf 12,.leaf 12],.split [.leaf 98313,.split [.leaf 98313,.leaf 131008719134136553806683110108843701539099,.leaf 49327211182883297432608486842734628037025371340333584411,.split [.leaf 24,.leaf 24,.leaf 131349006612225017039682837522670931775513,.split [.leaf 2,.leaf 1649267508269,.leaf 2,.leaf 13832667355379034350528825235705276968701560705670311024228247170943897637432702687250205013972646608607605,.leaf 2,.leaf 26,.leaf 2,.leaf 26,.leaf 2,.leaf 6,.leaf 2,.leaf 6,.leaf 2,.leaf 26,.leaf 2,.leaf 26],.leaf 24,.leaf 24,.leaf 87112293963594934471958652518711251014735,.leaf 1099511728245,.leaf 24,.leaf 24,.leaf 8,.leaf 8,.leaf 24,.leaf 24,.leaf 8,.leaf 8],.leaf 28,.leaf 28,.leaf 28,.leaf 28],.leaf 30,.leaf 30,.leaf 22,.leaf 22,.leaf 30,.leaf 30],.leaf 10384594035017173846114238577346621,.split [.leaf 98313,.split [.leaf 98313,.leaf 16,.leaf 521516883509295148502277020285753020896648186644878700614159851214634167570459,.leaf 16,.leaf 10,.leaf 16,.leaf 10,.leaf 16],.leaf 32,.leaf 32,.leaf 22,.leaf 22,.leaf 32,.leaf 32],.leaf 20,.leaf 65635,.leaf 20]]]

private theorem w34p137check : Rejected w34p137rules [w34p137r3,w34p137r5,w34p137r2,w34p137r4,w34p137r7,w34p137r0,w34p137r1] :=
  certify _ _ w34p137tree (by decide +kernel)

theorem w34p137 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p137rules)
    (h3 : f 22 * D.e + (D.d * D.g + (D.a * (1-D.c) + (-1))) = 0)
    (h5 : f 50 * D.e + (D.c * (1-D.a) + (D.d * (1-D.c) + (-1))) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (f 15 * D.e + (D.d * (1-D.a) + (D.a * D.g + (-1))))) = 0)
    (h4 : f 41 * D.c + (f 39 * D.a + (f 38 * (1-D.c) + (D.d * D.e + (-1)))) = 0)
    (h7 : f 74 * D.a + (f 71 * D.e + (f 70 * (1-D.a) + (D.c * D.g + (-1)))) = 0)
    (h0 : f 6 * D.c + (f 3 * (1-D.c) + (f 2 * D.g + (f 1 * D.e + (D.a * (1-D.a) + (-1))))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1))))) = 0)
    : False := by
  apply w34p137check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mdg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 22)) (by decide) h3
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 50)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 15)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mde.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 38)) D.rep_ma (hf 39)) D.rep_mc (hf 41)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_me (hf 71)) D.rep_ma (hf 74)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_meL (hf 1)) D.rep_mgL (hf 2)) D.rep_mtL (hf 3)) D.rep_mcL (hf 6)) (by decide) h0
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1

end Letac.Wide
