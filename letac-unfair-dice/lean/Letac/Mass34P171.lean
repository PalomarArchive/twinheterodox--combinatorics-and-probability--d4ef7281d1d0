module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P147

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p171r3 : List Pick := [((Quad.plus mde (Quad.plus mat (Quad.opposite mI))),[])]
def w34p171r5 : List Pick := (choose 43 me [((Quad.plus mcb (Quad.plus mdg (Quad.opposite mI))),[])])
def w34p171r2 : List Pick := (choose 20 mc (choose 17 mt [((Quad.plus mag (Quad.opposite mI)),[])]))
def w34p171r4 : List Pick := (choose 34 mc (choose 31 mt (choose 29 me [((Quad.plus mdb (Quad.opposite mI)),[])])))
def w34p171r6 : List Pick := (choose 53 ma (choose 50 me (choose 49 mb [((Quad.plus mcg (Quad.plus mdt (Quad.opposite mI))),[])])))
def w34p171r7 : List Pick := (choose 68 md (choose 67 ma (choose 63 mb [((Quad.plus mce (Quad.opposite mI)),[])])))

def w34p171rules : Rules := [[34, 106], [40, 98], [40, 100], [34, 134], [34, 136], [58, 68, 86], [40, 68, 86]]

private def w34p171tree : Tree :=
  .split [.split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 1108101663771,.leaf 309485038356154034321199221,.leaf 311902879907320105885864053,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 24711493519465864532397922383318345023616412655571537947,.leaf 309485038356154034321199221,.leaf 311902879907320105885864053,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 262017427721420100416321510341086172908589,.leaf 1649267541001,.leaf 309485028628378796251253805,.leaf 5232861987227159597757187083045915,.leaf 65599],.split [.leaf 98313,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 2,.leaf 5192297175273420902372305698656373,.leaf 2,.leaf 4,.leaf 2],.leaf 1649267541001,.leaf 5192297174064494794527283192368173,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 2,.leaf 5192297175273420758257091852996635,.leaf 2,.leaf 4,.leaf 2],.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 2,.leaf 2928712613881783868697042584741150088781273403515,.leaf 2,.leaf 4,.leaf 2],.leaf 1099511728155,.leaf 65599],.leaf 18446745744451930193],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 61395609182697129190760592484980125317871270516127798371,.leaf 6,.leaf 6,.leaf 8,.leaf 8,.leaf 6,.leaf 6],.leaf 87792855857899451171624678417789834334331,.leaf 311902879907320067231158371,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.split [.leaf 98313,.split [.leaf 98313,.leaf 61395609182697129190760592484980125317871270516127798371,.leaf 6,.leaf 6,.leaf 8,.leaf 8,.leaf 6,.leaf 6],.leaf 9281502762669541101298080561009247380583797900534013864581073223529517436563906743578494712131580495827067,.leaf 87792855857899451171615382988137466794101,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 1099511729197,.leaf 131008729437601091853542778745691834649645,.leaf 10,.leaf 18446745229055855641,.leaf 10],.split [.leaf 98313,.leaf 464227542690365223674678281,.leaf 1649267541001,.leaf 1099511729197,.leaf 465436468509979857144417325,.leaf 12,.leaf 18446745229055855641,.leaf 65599],.leaf 65617]]]

private theorem w34p171check : Rejected w34p171rules [w34p171r3,w34p171r5,w34p171r2,w34p171r4,w34p171r6,w34p171r7] :=
  certify _ _ w34p171tree (by decide +kernel)

theorem w34p171 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p171rules)
    (h3 : D.d * D.e + (D.a * (1-D.c) + (-1)) = 0)
    (h5 : f 43 * D.e + (D.c * (1-D.a) + (D.d * D.g + (-1))) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (D.a * D.g + (-1))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 29 * D.e + (D.d * (1-D.a) + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 50 * D.e + (f 49 * (1-D.a) + (D.c * D.g + (D.d * (1-D.c) + (-1))))) = 0)
    (h7 : f 68 * D.d + (f 67 * D.a + (f 63 * (1-D.a) + (D.c * D.e + (-1)))) = 0)
    : False := by
  apply w34p171check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mde.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) (by decide) h3
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 43)) (by decide) h5
  · exact finish (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_ma (hf 67)) D.rep_md (hf 68)) (by decide) h7

end Letac.Wide
