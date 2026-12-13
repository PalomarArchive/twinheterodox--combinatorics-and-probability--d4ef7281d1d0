module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P96

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p107r3 : List Pick := (choose 23 mg [((Quad.plus mde (Quad.plus mat (Quad.opposite mI))),[])])
def w34p107r5 : List Pick := (choose 51 mg [((Quad.plus mcb (Quad.plus mdt (Quad.opposite mI))),[])])
def w34p107r1 : List Pick := (choose 13 mc (choose 10 mt (choose 9 mg [((Quad.plus mdb (Quad.plus mae (Quad.opposite mI))),[])])))
def w34p107r4 : List Pick := (choose 48 mc (choose 46 ma (choose 45 mt [((Quad.plus mdg (Quad.opposite mI)),[])])))
def w34p107r6 : List Pick := (choose 67 ma (choose 65 mg (choose 63 mb [((Quad.plus mce (Quad.opposite mI)),[])])))
def w34p107r0 : List Pick := (choose 6 mcL (choose 3 mtL (choose 2 mgL (choose 1 meL [((Quad.plus mabL (Quad.opposite mIL)),[])]))))
def w34p107r2 : List Pick := (choose 20 mc (choose 19 md (choose 17 mt (choose 15 me [((Quad.plus mag (Quad.opposite mI)),[])]))))

def w34p107rules : Rules := [[2, 21], [31, 90], [18, 38], [40, 102], [12, 126], [90, 134], [18, 92], [96, 102], [26, 126], [92, 102], [18, 26, 102], [46, 96], [3, 20], [38, 46], [20, 134], [20, 92], [46, 92]]

private def w34p107tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 7788445756865478476478416869757009,.leaf 27670117244435795995,.split [.leaf 98311,.leaf 0,.leaf 27670117227255928363,.leaf 0,.split [.leaf 2,.leaf 130668434414456117035671349088939535342105,.leaf 2,.leaf 18446745740156967029,.leaf 2,.leaf 4,.leaf 2,.leaf 4,.leaf 2,.leaf 6,.leaf 2,.leaf 6,.leaf 2,.leaf 4,.leaf 2,.leaf 4],.leaf 0,.leaf 1099511728209,.leaf 0,.leaf 8,.leaf 0,.leaf 8,.leaf 0,.leaf 8,.leaf 0,.leaf 8,.leaf 0],.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 12,.leaf 12,.leaf 14,.leaf 14,.leaf 12,.leaf 12],.leaf 1103806695451,.leaf 1099511728227,.split [.leaf 98313,.split [.leaf 98313,.leaf 16,.leaf 61299823130391268319748789177358194353917223438976651291,.leaf 16,.leaf 10,.leaf 16,.leaf 10,.leaf 16],.leaf 18,.leaf 18,.leaf 14,.leaf 14,.leaf 18,.leaf 18],.leaf 20,.leaf 65599,.leaf 20]],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98311,.leaf 0,.leaf 257459263311069516896004864748130083396965463156945261633,.leaf 0,.leaf 1649267541003,.leaf 0,.leaf 1099511728209,.leaf 0,.leaf 8,.leaf 0,.leaf 8,.leaf 0,.leaf 8,.leaf 0,.leaf 8,.leaf 0],.leaf 110339681174559521904063593264944711113174504674219331611,.split [.leaf 98311,.leaf 0,.leaf 1649267508267,.leaf 0,.split [.leaf 2,.leaf 7788445756865478548536019497588745,.leaf 2,.leaf 73559789638152811446306291001291394522061372296850937901,.leaf 2,.leaf 4,.leaf 2,.leaf 4,.leaf 2,.leaf 6,.leaf 2,.leaf 6,.leaf 2,.leaf 4,.leaf 2,.leaf 4],.leaf 0,.leaf 1099511728209,.leaf 0,.leaf 8,.leaf 0,.leaf 8,.leaf 0,.leaf 8,.leaf 0,.leaf 8,.leaf 0],.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 12,.leaf 12,.leaf 22,.leaf 22,.leaf 12,.leaf 12],.split [.leaf 98313,.split [.leaf 98313,.leaf 131008719134136553806683110108843701539099,.leaf 49327211182883297432608486842734628037025371340333584411,.split [.leaf 24,.leaf 131349006612225017039682837522670931775513,.leaf 24,.split [.leaf 2,.leaf 1649267508305,.leaf 2,.leaf 822752304138343654442316456209501921831905669295049581711693941,.leaf 2,.leaf 26,.leaf 2,.leaf 26,.leaf 2,.leaf 6,.leaf 2,.leaf 6,.leaf 2,.leaf 26,.leaf 2,.leaf 26],.leaf 24,.leaf 87112293963594934471958652518711251014699,.leaf 24,.leaf 1099511728245,.leaf 24,.leaf 8,.leaf 24,.leaf 8,.leaf 24,.leaf 8,.leaf 24,.leaf 8],.leaf 28,.leaf 28,.leaf 28,.leaf 28],.leaf 30,.leaf 30,.leaf 22,.leaf 22,.leaf 30,.leaf 30],.leaf 10384594035017173846114238577346657,.split [.leaf 98313,.split [.leaf 98313,.leaf 16,.leaf 2929180728991701721465314657816867551240221656750175649674898006169183514368158142527,.leaf 16,.leaf 10,.leaf 16,.leaf 10,.leaf 16],.leaf 32,.leaf 32,.leaf 22,.leaf 22,.leaf 32,.leaf 32],.leaf 20,.leaf 65599,.leaf 20]]]

private theorem w34p107check : Rejected w34p107rules [w34p107r3,w34p107r5,w34p107r1,w34p107r4,w34p107r6,w34p107r0,w34p107r2] :=
  certify _ _ w34p107tree (by decide +kernel)

theorem w34p107 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p107rules)
    (h3 : f 23 * D.g + (D.d * D.e + (D.a * (1-D.c) + (-1))) = 0)
    (h5 : f 51 * D.g + (D.c * (1-D.a) + (D.d * (1-D.c) + (-1))) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (f 9 * D.g + (D.d * (1-D.a) + (D.a * D.e + (-1))))) = 0)
    (h4 : f 48 * D.c + (f 46 * D.a + (f 45 * (1-D.c) + (D.d * D.g + (-1)))) = 0)
    (h6 : f 67 * D.a + (f 65 * D.g + (f 63 * (1-D.a) + (D.c * D.e + (-1)))) = 0)
    (h0 : f 6 * D.c + (f 3 * (1-D.c) + (f 2 * D.g + (f 1 * D.e + (D.a * (1-D.a) + (-1))))) = 0)
    (h2 : f 20 * D.c + (f 19 * D.d + (f 17 * (1-D.c) + (f 15 * D.e + (D.a * D.g + (-1))))) = 0)
    : False := by
  apply w34p107check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mde.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 23)) (by decide) h3
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 51)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdg.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 45)) D.rep_ma (hf 46)) D.rep_mc (hf 48)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_mg (hf 65)) D.rep_ma (hf 67)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_meL (hf 1)) D.rep_mgL (hf 2)) D.rep_mtL (hf 3)) D.rep_mcL (hf 6)) (by decide) h0
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 15)) D.rep_mt (hf 17)) D.rep_md (hf 19)) D.rep_mc (hf 20)) (by decide) h2

end Letac.Wide
