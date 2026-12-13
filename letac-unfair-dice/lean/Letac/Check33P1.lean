module

public import Letac.GridAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Place24P1

@[expose] public section
noncomputable section
namespace Letac.Grid
open Packed

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def g33p1r1 : List Pick := (append 11 mc (append 8 mt [((Quad.plus mdb (Quad.plus mae (Quad.opposite mI))),[])]))
def g33p1r2 : List Pick := (append 16 md (append 13 me [((Quad.plus mat (Quad.opposite mI)),[])]))
def g33p1r4 : List Pick := (append 33 ma (append 30 mb [((Quad.plus mdt (Quad.opposite mI)),[])]))
def g33p1r5 : List Pick := (append 40 md (append 37 me [((Quad.plus mcb (Quad.opposite mI)),[])]))
def g33p1r6 : List Pick := (append 45 ma (append 42 mb [((Quad.plus mce (Quad.opposite mI)),[])]))

def g33p1rules : Rules := []

private def g33p1tree : Tree :=
  .split [.leaf 24580,.split [.leaf 24580,.split [.leaf 24580,.split [.leaf 24580,.leaf 549490383469868014682555381748072787550450762500,.split [.leaf 24580,.leaf 21948214643935585724167596135986485019652,.leaf 412316885508,.leaf 16406],.leaf 4611686435039240717],.split [.leaf 24580,.leaf 6917529444252926465,.leaf 22033285215383371144056421183712976192259,.split [.leaf 24580,.leaf 412316885508,.leaf 2608374942890865626089808229870052071008143929382471508441553799529484,.leaf 16406]],.leaf 16394],.split [.leaf 24580,.split [.leaf 24580,.leaf 54530252564548454037129624467945002402583,.leaf 32922320302745730640510630471489502069526,.leaf 32922320302745730640510630471489502069526],.split [.leaf 24580,.leaf 1947111439216369637133991989494531,.leaf 6917529444252926465,.split [.leaf 24580,.leaf 116359121667123383306838789,.leaf 116056883402777093723939584,.leaf 16406]],.leaf 274877931780],.split [.leaf 24580,.split [.leaf 24580,.leaf 116056883456820289252385550,.split [.leaf 24580,.leaf 548063147091550116026762827589704546727931962382,.leaf 6917529446400410399,.leaf 16406],.leaf 2601635008047829630095716952047482827700061093102090220434593035600659],.split [.leaf 24580,.leaf 3245185653850076544266753510761375,.leaf 1952182117779625241291650829951894,.leaf 15348901199548065273616661026522392588965738519208158038],.leaf 16394]],.split [.leaf 24580,.split [.leaf 24580,.split [.leaf 24580,.split [.leaf 24580,.leaf 6917529306813981444,.leaf 412316885508,.leaf 16406],.split [.leaf 24580,.leaf 3250256256250996451459096788354053,.leaf 412316885508,.leaf 16406],.leaf 4611686435039240717],.split [.leaf 24580,.leaf 549490416136975239092647874225117571972557980420,.leaf 116056883384762833727144709,.split [.leaf 24580,.leaf 412316885508,.leaf 103245778706230441265544344759439256937794569013946048409789443,.leaf 16406]],.leaf 16394],.split [.leaf 24580,.split [.leaf 24580,.split [.leaf 24580,.leaf 116056885690605846162064388,.leaf 412316885508,.leaf 16406],.split [.leaf 24580,.leaf 914865847247771817758293153256655673309163193351,.leaf 412316885508,.leaf 16406],.leaf 4611686439334208277],.split [.leaf 24580,.split [.leaf 24580,.leaf 412316885508,.leaf 1947111439216369709191590322390019,.leaf 16406],.leaf 6917529444252926465,.leaf 4611686439334208277],.leaf 274877931780],.split [.leaf 24580,.split [.leaf 24580,.split [.leaf 24580,.leaf 1298074331899518471396297095004929,.leaf 270799395303036254060299408,.leaf 16406],.split [.leaf 24580,.leaf 3250256256250989461872472961860631,.leaf 270799395303036254060299408,.leaf 16406],.leaf 1303144894405879287676320245375775],.split [.leaf 24580,.leaf 116056885672591305918661407,.leaf 6917529444252926486,.leaf 6953558241271890454],.leaf 16394]],.leaf 16415]

private theorem g33p1check : Refuted g33p1rules [g33p1r1,g33p1r2,g33p1r4,g33p1r5,g33p1r6] :=
  Grid.certified _ _ g33p1tree (by decide +kernel)

theorem g33p1 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban f g33p1rules)
    (h1 : f 11 * D.c + (f 8 * (1-D.c) + (D.d * (1-D.a) + (D.a * D.e + (-1)))) = 0)
    (h2 : f 16 * D.d + (f 13 * D.e + (D.a * (1-D.c) + (-1))) = 0)
    (h4 : f 33 * D.a + (f 30 * (1-D.a) + (D.d * (1-D.c) + (-1))) = 0)
    (h5 : f 40 * D.d + (f 37 * D.e + (D.c * (1-D.a) + (-1))) = 0)
    (h6 : f 45 * D.a + (f 42 * (1-D.a) + (D.c * D.e + (-1))) = 0)
    : False := by
  apply g33p1check D f hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact ((((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := f)).step D.rep_mt (hf 8)).step D.rep_mc (hf 11)).finish (by decide) h1
  · exact ((((D.rep_mat.add D.rep_mI.neg).init (f := f)).step D.rep_me (hf 13)).step D.rep_md (hf 16)).finish (by decide) h2
  · exact ((((D.rep_mdt.add D.rep_mI.neg).init (f := f)).step D.rep_mb (hf 30)).step D.rep_ma (hf 33)).finish (by decide) h4
  · exact ((((D.rep_mcb.add D.rep_mI.neg).init (f := f)).step D.rep_me (hf 37)).step D.rep_md (hf 40)).finish (by decide) h5
  · exact ((((D.rep_mce.add D.rep_mI.neg).init (f := f)).step D.rep_mb (hf 42)).step D.rep_ma (hf 45)).finish (by decide) h6

end Letac.Grid
