module

public import Letac.GridAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis25P36

@[expose] public section
noncomputable section
namespace Letac.Grid
open Packed

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def g33p3r2 : List Pick := [((Quad.plus mde (Quad.plus mat (Quad.opposite mI))),[])]
def g33p3r5 : List Pick := (append 40 md (append 37 me [((Quad.plus mcb (Quad.opposite mI)),[])]))
def g33p3r1 : List Pick := (append 11 mc (append 10 md (append 8 mt [((Quad.plus mae (Quad.opposite mI)),[])])))
def g33p3r3 : List Pick := (append 23 mc (append 20 mt (append 19 me [((Quad.plus mdb (Quad.opposite mI)),[])])))
def g33p3r4 : List Pick := (append 33 ma (append 31 me (append 30 mb [((Quad.plus mdt (Quad.opposite mI)),[])])))
def g33p3r6 : List Pick := (append 46 md (append 45 ma (append 42 mb [((Quad.plus mce (Quad.opposite mI)),[])])))

def g33p3rules : Rules := []

private def g33p3tree : Tree :=
  .split [.split [.leaf 24580,.split [.leaf 24580,.split [.leaf 24580,.leaf 6177873015918305088574497004075507648375944876602188556,.split [.leaf 24580,.split [.leaf 24580,.leaf 412316885764,.leaf 412316885508,.leaf 274877932953,.leaf 119138152228030859936574210319237632232506055141566149414130846087269608641379369184875190488182124708535393410553106198945785101,.leaf 77371257301209895728604429,.leaf 274877932813,.leaf 16415],.leaf 77371259444923315135734806,.leaf 4611686443629175821,.split [.leaf 24580,.leaf 412316885764,.leaf 412316885508,.leaf 274877932953,.leaf 32922320297675128239597730879907641189772,.leaf 77371257301209895728604429,.leaf 274877932813,.leaf 16415],.leaf 274877932557,.leaf 274877948950,.leaf 16415],.leaf 274877932310,.leaf 412316885252,.leaf 77371257157094699062813453,.leaf 4611686298674029324,.leaf 16415],.leaf 4611686436112982541,.leaf 77673493133612934139847181,.split [.leaf 24580,.leaf 77371259516980771734709004,.leaf 412316885252,.leaf 274877932310,.leaf 6917529311108948758,.leaf 274877931806,.leaf 4611686307263963916,.leaf 16415],.leaf 4611686441481691670,.leaf 4611686435039240717,.leaf 16415],.split [.leaf 24580,.split [.leaf 24580,.split [.leaf 24580,.leaf 29287259540661470614873152998928116495614683859284605904575405368409784869974,.leaf 1308215497109023750257960120509462,.leaf 4611686443629175830,.leaf 977025974788228048612592938710014701716521306912698608430277944473287572482275976213,.leaf 274877932557,.leaf 274877948950,.leaf 16415],.split [.leaf 24580,.leaf 32667108542766837320197892302775588512908,.leaf 77371259444923315135734806,.leaf 4611686443629175830,.split [.leaf 24580,.leaf 412316885764,.leaf 412316885508,.leaf 274877932953,.leaf 4611686447924143513,.leaf 77371257301209895728604438,.leaf 274877932813,.leaf 16415],.leaf 274877932557,.leaf 274877948950,.leaf 16415],.leaf 274877932310,.leaf 412316885252,.leaf 116359114749594355665756950,.leaf 4611686298674029324,.leaf 16415],.leaf 4611686436112982551,.leaf 77673493133612934139847181,.split [.leaf 24580,.split [.leaf 24580,.leaf 412316885508,.leaf 77371257319224289943118870,.leaf 4611686443629175830,.split [.leaf 24580,.leaf 6917529313256432909,.leaf 24444432700628286379039699546584202137991971544556834886190794830633473115133249362921039125,.leaf 77371257157094703357781261,.leaf 1096126250201603648343873612536183562856088757526,.leaf 21948215262549233378043843053304827372932,.leaf 1298074333108444363068528897582349,.leaf 16415],.leaf 274877932557,.leaf 274877948950,.leaf 16415],.leaf 412316885252,.leaf 274877932310,.leaf 6917529311108948749,.leaf 274877931806,.leaf 4611686307263963916,.leaf 16415],.leaf 4611686441481691670,.leaf 4611686435039240726,.leaf 16415],.split [.leaf 24580,.leaf 77673490917841223836262924,.leaf 412316877077,.leaf 77673493133612934139847181,.leaf 6917529306813981197,.leaf 4611686441481691670,.split [.leaf 24580,.leaf 6917529311108948749,.split [.leaf 24580,.leaf 6917529315403916310,.leaf 412316877581,.leaf 1298074331899518561468155424695317,.leaf 77371257319224296385569805,.leaf 274877932557,.leaf 274877948950,.leaf 16415],.leaf 275951674125,.leaf 193428135840098962395702038,.leaf 6935543709618430732,.leaf 4611686307263963916,.leaf 16415],.leaf 16415]]]

private theorem g33p3check : Refuted g33p3rules [g33p3r2,g33p3r5,g33p3r1,g33p3r3,g33p3r4,g33p3r6] :=
  Grid.certified _ _ g33p3tree (by decide +kernel)

theorem g33p3 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban f g33p3rules)
    (h2 : D.d * D.e + (D.a * (1-D.c) + (-1)) = 0)
    (h5 : f 40 * D.d + (f 37 * D.e + (D.c * (1-D.a) + (-1))) = 0)
    (h1 : f 11 * D.c + (f 10 * D.d + (f 8 * (1-D.c) + (D.a * D.e + (-1)))) = 0)
    (h3 : f 23 * D.c + (f 20 * (1-D.c) + (f 19 * D.e + (D.d * (1-D.a) + (-1)))) = 0)
    (h4 : f 33 * D.a + (f 31 * D.e + (f 30 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h6 : f 46 * D.d + (f 45 * D.a + (f 42 * (1-D.a) + (D.c * D.e + (-1)))) = 0)
    : False := by
  apply g33p3check D f hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ((D.rep_mde.add (D.rep_mat.add D.rep_mI.neg)).init (f := f)).finish (by decide) h2
  · exact ((((D.rep_mcb.add D.rep_mI.neg).init (f := f)).step D.rep_me (hf 37)).step D.rep_md (hf 40)).finish (by decide) h5
  · exact (((((D.rep_mae.add D.rep_mI.neg).init (f := f)).step D.rep_mt (hf 8)).step D.rep_md (hf 10)).step D.rep_mc (hf 11)).finish (by decide) h1
  · exact (((((D.rep_mdb.add D.rep_mI.neg).init (f := f)).step D.rep_me (hf 19)).step D.rep_mt (hf 20)).step D.rep_mc (hf 23)).finish (by decide) h3
  · exact (((((D.rep_mdt.add D.rep_mI.neg).init (f := f)).step D.rep_mb (hf 30)).step D.rep_me (hf 31)).step D.rep_ma (hf 33)).finish (by decide) h4
  · exact (((((D.rep_mce.add D.rep_mI.neg).init (f := f)).step D.rep_mb (hf 42)).step D.rep_ma (hf 45)).step D.rep_md (hf 46)).finish (by decide) h6

end Letac.Grid
