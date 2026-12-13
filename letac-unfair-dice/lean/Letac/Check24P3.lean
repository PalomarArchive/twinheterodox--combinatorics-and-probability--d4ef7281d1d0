module

public import Letac.GridAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P132

@[expose] public section
noncomputable section
namespace Letac.Grid
open Packed

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def g24p3r2 : List Pick := [((Quad.plus mcd (Quad.plus mae (Quad.opposite mI))),[])]
def g24p3r3 : List Pick := (append 20 me (append 19 md [((Quad.plus mat (Quad.opposite mI)),[])]))
def g24p3r4 : List Pick := (append 26 me (append 25 md [((Quad.plus mcb (Quad.opposite mI)),[])]))
def g24p3r1 : List Pick := (append 11 mc (append 9 mt (append 8 me [((Quad.plus mad (Quad.opposite mI)),[])])))
def g24p3r5 : List Pick := (append 40 ma (append 37 md (append 36 mb [((Quad.plus mce (Quad.opposite mI)),[])])))

def g24p3rules : Rules := []

private def g24p3tree : Tree :=
  .split [.split [.leaf 24580,.split [.leaf 24580,.split [.leaf 24580,.leaf 77673488648027154449195780,.leaf 257511836917459156941121171596440373241196233195153389778936579,.leaf 1298074293818355153535341726573316,.leaf 21778072816508610669796378460549038498564,.leaf 274877948676,.leaf 274877932292,.leaf 16415],.split [.leaf 24580,.split [.leaf 24580,.leaf 116056883402777226867917313,.leaf 21948213989827876006396631292207299585028,.leaf 43726288068916366935471014104707473941508,.leaf 1947111400530743427480256908387072,.leaf 4611686439334208516,.leaf 4611686439334224900,.leaf 16415],.split [.leaf 24580,.leaf 412316885252,.leaf 77673490827769368727798531,.leaf 32752179114214620322239761864854048105216,.leaf 21778073450333875120597112748738946835460,.leaf 4611686439334208516,.leaf 4611686439334224900,.leaf 16415],.split [.leaf 24580,.leaf 21778073460475076597879177805892149076736,.leaf 65504358253782291334667925497964237235204,.leaf 154742518835803003098850308,.leaf 6917529306813981462,.leaf 4611686439334208516,.leaf 4611686439334224900,.leaf 16415],.split [.leaf 24580,.leaf 360757600131118033546896938084408473058501494552106416939820033,.leaf 1298074331899518471396158582317824,.leaf 4611686435039240717,.leaf 21863143403168244698140303742581493244931,.leaf 4611686439334208516,.leaf 4611686439334224900,.leaf 16415],.leaf 274877948676,.leaf 274877932292,.leaf 16415],.leaf 274877932063],.split [.leaf 24580,.split [.leaf 24580,.leaf 77975720138959607688094467,.split [.leaf 24580,.leaf 412316885252,.leaf 18413892105728398395431902475884269108555148064926508036,.leaf 1308215496806792259325512250319876,.leaf 308933848323490719446353511027524024733246497926776580923761685,.leaf 43556144958626985356826060868781309191172,.leaf 77371259516980908099937284,.leaf 16415],.leaf 4611686439334208260,.leaf 1313286138195560409544947702719242,.leaf 274877948676,.leaf 274877932292,.leaf 16415],.split [.leaf 24580,.leaf 77975720138959607688094467,.leaf 6917529444252926468,.leaf 4611686439334208260,.leaf 1308215537608036311432897199366912,.leaf 274877948676,.leaf 274877932292,.leaf 16415],.leaf 274877932063],.leaf 274877931807]]

private theorem g24p3check : Refuted g24p3rules [g24p3r2,g24p3r3,g24p3r4,g24p3r1,g24p3r5] :=
  Grid.certified _ _ g24p3tree (by decide +kernel)

theorem g24p3 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban f g24p3rules)
    (h2 : D.c * D.d + (D.a * D.e + (-1)) = 0)
    (h3 : f 20 * D.e + (f 19 * D.d + (D.a * (1-D.c) + (-1))) = 0)
    (h4 : f 26 * D.e + (f 25 * D.d + (D.c * (1-D.a) + (-1))) = 0)
    (h1 : f 11 * D.c + (f 9 * (1-D.c) + (f 8 * D.e + (D.a * D.d + (-1)))) = 0)
    (h5 : f 40 * D.a + (f 37 * D.d + (f 36 * (1-D.a) + (D.c * D.e + (-1)))) = 0)
    : False := by
  apply g24p3check D f hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact ((D.rep_mcd.add (D.rep_mae.add D.rep_mI.neg)).init (f := f)).finish (by decide) h2
  · exact ((((D.rep_mat.add D.rep_mI.neg).init (f := f)).step D.rep_md (hf 19)).step D.rep_me (hf 20)).finish (by decide) h3
  · exact ((((D.rep_mcb.add D.rep_mI.neg).init (f := f)).step D.rep_md (hf 25)).step D.rep_me (hf 26)).finish (by decide) h4
  · exact (((((D.rep_mad.add D.rep_mI.neg).init (f := f)).step D.rep_me (hf 8)).step D.rep_mt (hf 9)).step D.rep_mc (hf 11)).finish (by decide) h1
  · exact (((((D.rep_mce.add D.rep_mI.neg).init (f := f)).step D.rep_mb (hf 36)).step D.rep_md (hf 37)).step D.rep_ma (hf 40)).finish (by decide) h5

end Letac.Grid
