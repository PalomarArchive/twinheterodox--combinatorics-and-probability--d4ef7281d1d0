module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P49

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p151r3 : List Pick := (choose 22 me [((Quad.plus mdg (Quad.plus mat (Quad.opposite mI))),[])])
def w34p151r2 : List Pick := (choose 20 mc (choose 17 mt [((Quad.plus mde (Quad.plus mag (Quad.opposite mI))),[])]))
def w34p151r5 : List Pick := (choose 51 mg (choose 50 me [((Quad.plus mcb (Quad.plus mdt (Quad.opposite mI))),[])]))
def w34p151r6 : List Pick := (choose 68 md (choose 67 ma (choose 63 mb [((Quad.plus mce (Quad.opposite mI)),[])])))
def w34p151r0 : List Pick := (choose 6 mcL (choose 3 mtL (choose 2 mgL (choose 1 meL [((Quad.plus mabL (Quad.opposite mIL)),[])]))))
def w34p151r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt (choose 9 mg [((Quad.plus mae (Quad.opposite mI)),[])]))))
def w34p151r4 : List Pick := (choose 34 mc (choose 31 mt (choose 30 mg (choose 29 me [((Quad.plus mdb (Quad.opposite mI)),[])]))))
def w34p151r7 : List Pick := (choose 75 md (choose 74 ma (choose 71 me (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])]))))

def w34p151rules : Rules := [[2, 134], [4, 134], [6, 134], [18, 35], [24, 100], [26, 100], [100, 136], [45, 102], [40, 100], [44, 103], [24, 44], [12, 126], [44, 134], [44, 136], [19, 34], [2, 61], [5, 62], [68, 126], [26, 34, 44], [4, 63], [3, 60], [4, 148], [135, 150], [4, 26, 44], [40, 44]]

private def w34p151tree : Tree :=
  .split [.split [.split [.leaf 98313,.split [.leaf 98313,.leaf 36875676144337996144869876279965978403346490388847430683,.split [.leaf 98311,.leaf 0,.leaf 2,.leaf 0,.leaf 4,.leaf 0,.leaf 2,.leaf 0,.split [.leaf 98313,.leaf 6,.leaf 464227561137109318859133979,.leaf 6,.leaf 8,.leaf 6,.leaf 8,.leaf 6,.leaf 10,.leaf 6,.leaf 10,.leaf 6,.leaf 8,.leaf 6,.leaf 8,.leaf 6],.leaf 0,.leaf 2,.leaf 0,.leaf 4,.leaf 0,.leaf 2,.leaf 0],.leaf 1099511728685,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 14,.leaf 14],.split [.leaf 98313,.split [.leaf 98313,.leaf 464227533611108950421376027,.leaf 131348998945474032116837283225497562614847,.leaf 65581,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 14,.leaf 14],.split [.leaf 98313,.leaf 16,.leaf 14,.leaf 14],.leaf 1099511727167],.split [.split [.leaf 18,.leaf 18,.split [.leaf 98313,.split [.leaf 98311,.leaf 7788445608167611887251039465836553,.leaf 7788445756865478548535985137848365,.leaf 1099511729269,.leaf 1083197580779804399816020013,.split [.leaf 98313,.leaf 6,.leaf 7788445911607992610523542137770029,.leaf 6,.leaf 20,.leaf 6,.leaf 20,.leaf 6,.leaf 311902880195550464857706541,.leaf 6,.leaf 1099511730221,.leaf 6,.leaf 20,.leaf 6,.leaf 20,.leaf 6],.leaf 36779895195869841855082794636089062389324867232650563629,.leaf 1099511729269,.leaf 22,.leaf 22,.leaf 22,.leaf 22,.leaf 22,.leaf 22,.leaf 22,.leaf 22],.leaf 24,.leaf 24,.leaf 26,.leaf 26,.leaf 24,.leaf 24],.leaf 1099511727221],.split [.leaf 18,.leaf 18,.split [.leaf 98313,.split [.leaf 98311,.split [.leaf 28,.split [.leaf 30,.leaf 30,.leaf 773712552799940702910879753,.leaf 18446745740156962841,.leaf 30,.leaf 30,.leaf 32,.leaf 32,.leaf 30,.leaf 30,.leaf 34,.leaf 34,.leaf 30,.leaf 30,.leaf 32,.leaf 32],.leaf 28,.leaf 130307371944898497001670408575823616570593286255630439300450229181974715006694203402182872328486235214603435465863563990499791875,.leaf 28,.leaf 20,.leaf 28,.leaf 20,.leaf 28,.leaf 36,.leaf 28,.leaf 36,.leaf 28,.leaf 20,.leaf 28,.leaf 20],.leaf 36971457115642114198525061414449466033722470649563255323,.leaf 18446745744451932241,.leaf 1649267541003,.split [.leaf 28,.split [.leaf 30,.leaf 30,.leaf 1649267511303,.leaf 1234128443181305122691145684482957250229124302010215025084569627,.leaf 30,.leaf 30,.leaf 32,.leaf 32,.leaf 30,.leaf 30,.leaf 34,.leaf 34,.leaf 30,.leaf 30,.leaf 32,.leaf 32],.leaf 28,.split [.leaf 30,.leaf 30,.leaf 1649267511303,.leaf 24615711086660065931986988248840945538845295328394057845,.leaf 30,.leaf 30,.leaf 32,.leaf 32,.leaf 30,.leaf 30,.leaf 34,.leaf 34,.leaf 30,.leaf 30,.leaf 32,.leaf 32],.leaf 28,.leaf 20,.leaf 28,.leaf 20,.leaf 28,.leaf 309485028556321206508295285,.leaf 28,.leaf 65653,.leaf 28,.leaf 20,.leaf 28,.leaf 20],.split [.leaf 28,.split [.leaf 38,.leaf 38,.leaf 40,.leaf 40,.leaf 7808728471118482518419231075306761,.leaf 27629491961860466756147991274900817868282053608238944334019093034146617081994808652899635887268359343215637,.leaf 40,.leaf 40,.leaf 38,.leaf 38,.leaf 40,.leaf 40,.leaf 34,.leaf 34,.leaf 40,.leaf 40],.leaf 28,.split [.leaf 38,.leaf 38,.leaf 40,.leaf 40,.split [.leaf 98313,.leaf 114074017626677486468302730540584510828076715689614873823339180045239176568496425687975042129,.leaf 49016184979889871095220533032450477538263451583259517080630569711623640441697686000989445221,.leaf 1099511730293,.leaf 42,.leaf 42,.leaf 42,.leaf 42,.leaf 44,.leaf 44,.leaf 44,.leaf 44,.leaf 44,.leaf 44,.leaf 44,.leaf 44],.leaf 24519930138191956219192427419310042574324041988377253999,.leaf 40,.leaf 40,.leaf 38,.leaf 38,.leaf 40,.leaf 40,.leaf 34,.leaf 34,.leaf 40,.leaf 40],.leaf 28,.leaf 20,.leaf 28,.leaf 20,.leaf 28,.leaf 46,.leaf 28,.leaf 46,.leaf 28,.leaf 20,.leaf 28,.leaf 20],.leaf 36893489818161549941,.leaf 22,.leaf 22,.leaf 22,.leaf 22,.leaf 22,.leaf 22,.leaf 22,.leaf 22],.leaf 24,.leaf 24,.leaf 26,.leaf 26,.leaf 24,.leaf 24],.split [.leaf 98313,.leaf 464227533611108357715889233,.leaf 24,.leaf 24,.leaf 26,.leaf 26,.leaf 24,.leaf 24]],.leaf 48,.leaf 48]]

private theorem w34p151check : Rejected w34p151rules [w34p151r3,w34p151r2,w34p151r5,w34p151r6,w34p151r0,w34p151r1,w34p151r4,w34p151r7] :=
  certify _ _ w34p151tree (by decide +kernel)

theorem w34p151 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p151rules)
    (h3 : f 22 * D.e + (D.d * D.g + (D.a * (1-D.c) + (-1))) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (D.d * D.e + (D.a * D.g + (-1)))) = 0)
    (h5 : f 51 * D.g + (f 50 * D.e + (D.c * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h6 : f 68 * D.d + (f 67 * D.a + (f 63 * (1-D.a) + (D.c * D.e + (-1)))) = 0)
    (h0 : f 6 * D.c + (f 3 * (1-D.c) + (f 2 * D.g + (f 1 * D.e + (D.a * (1-D.a) + (-1))))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1))))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 30 * D.g + (f 29 * D.e + (D.d * (1-D.a) + (-1))))) = 0)
    (h7 : f 75 * D.d + (f 74 * D.a + (f 71 * D.e + (f 70 * (1-D.a) + (D.c * D.g + (-1))))) = 0)
    : False := by
  apply w34p151check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mdg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 22)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mde.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mcb.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 50)) D.rep_mg (hf 51)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_ma (hf 67)) D.rep_md (hf 68)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_meL (hf 1)) D.rep_mgL (hf 2)) D.rep_mtL (hf 3)) D.rep_mcL (hf 6)) (by decide) h0
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mg (hf 30)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_me (hf 71)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h7

end Letac.Wide
