module

public import Letac.GridAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis25P30

@[expose] public section
noncomputable section
namespace Letac.Grid
open Packed

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def g24p4r3 : List Pick := (append 20 me [((Quad.plus mcd (Quad.plus mat (Quad.opposite mI))),[])])
def g24p4r2 : List Pick := (append 17 mc (append 15 mt [((Quad.plus mae (Quad.opposite mI)),[])]))
def g24p4r4 : List Pick := (append 26 me (append 25 md [((Quad.plus mcb (Quad.opposite mI)),[])]))
def g24p4r0 : List Pick := (append 5 mcL (append 3 mtL (append 2 meL [((Quad.plus mabL (Quad.opposite mIL)),[])])))
def g24p4r1 : List Pick := (append 11 mc (append 9 mt (append 8 me [((Quad.plus mad (Quad.opposite mI)),[])])))
def g24p4r5 : List Pick := (append 40 ma (append 37 md (append 36 mb [((Quad.plus mce (Quad.opposite mI)),[])])))
def g24p4r6 : List Pick := (append 46 maH (append 44 meH (append 43 mdH (append 42 mbH [((Quad.plus mctH (Quad.opposite mIH)),[])]))))

def g24p4rules : Rules := []

private def g24p4tree : Tree :=
  .split [.leaf 24580,.split [.leaf 24580,.split [.leaf 24580,.split [.leaf 24579,.leaf 6917529444252926725,.leaf 21778073460475117096894134895970575467335,.leaf 274877932054,.leaf 412316885507,.split [.leaf 24580,.leaf 6917529448547894276,.leaf 550917642136679628303159205464529920588649612357,.leaf 274877932319,.leaf 6917529452842861590,.leaf 4611686440407950340,.leaf 16397,.leaf 16415],.leaf 16388,.leaf 16406],.leaf 6917529444252926477,.split [.leaf 24579,.leaf 6917529449621635854,.leaf 1947111401437437756162439286645575,.leaf 274877932054,.leaf 16140901343668773406,.split [.leaf 24580,.leaf 412316877324,.leaf 369657185248093964176097006672705991490416952335,.leaf 274877932319,.leaf 6917529311108948766,.leaf 6177873197178762062231412039680814205531588436498072592,.leaf 16397,.leaf 16415],.leaf 16388,.leaf 16406]],.split [.leaf 24580,.split [.leaf 24579,.leaf 6917529444252926725,.leaf 412316885507,.split [.leaf 24580,.leaf 6917529448547894276,.leaf 6917529452842861590,.leaf 2601635110490130095277985234525686910283723705885333307314309745935362,.leaf 29287259547401506695005530240090314252720671092142471267918812025938413372418,.leaf 274877932319,.leaf 16397,.leaf 16415],.leaf 77975722408773819882816320,.leaf 274877932054,.leaf 16388,.leaf 16406],.split [.leaf 24579,.leaf 116056883384762838022112012,.leaf 6917529444252926734,.split [.leaf 24580,.leaf 116056883366748435217663169,.leaf 6917529306813981188,.leaf 548063136117444436934207098664532457965112820801,.split [.leaf 24580,.leaf 8243630452395876063294081194080614419858518008936514907990658379414540792072204155285947731,.leaf 2608374995116352040561746504437568528524913365073933979420729037309185,.leaf 1826877123312235731483810144101254493484705965471,.leaf 116056883438806033550558355,.leaf 16406,.leaf 2601219341153352766175391732802957,.leaf 16415],.leaf 274877932319,.leaf 16397,.leaf 16415],.split [.leaf 24580,.leaf 141557469202652643224891945612741898748940,.leaf 412316885251,.split [.leaf 24580,.split [.leaf 24577,.leaf 412316886273,.leaf 3245185656267930615439960964105729,.leaf 102844044123329970927550621142496980027523068730969623218906634,.leaf 412316877322,.leaf 274877932548,.leaf 77371257319224289943119369,.leaf 274877931807,.leaf 6917529311108949002,.leaf 16388,.leaf 102844044123330157896997940270952067008035170646020960964093450,.leaf 16397,.leaf 77371259553009713708811859,.leaf 16406,.leaf 4611686452219111053,.leaf 16415],.leaf 43535115989731064723526969841033928754576867527028493193333318006282744038657,.leaf 18389947226850552640393693116936578922597856376510244109,.leaf 9194973616279756222761426360075051733001261988928578890,.leaf 16406,.leaf 77371259516980913468630413,.leaf 16415],.leaf 548063136117444436934207098664532457965112820801,.leaf 274877932319,.leaf 16397,.leaf 16415],.leaf 274877931780,.leaf 16388,.leaf 16406],.split [.leaf 24579,.leaf 116056883384762838022112013,.leaf 412316885507,.split [.leaf 24580,.leaf 412316877324,.leaf 6917529311108948766,.leaf 734192305250888214485259786066109316997739451067387502410940823516101545166234510346,.leaf 77673495439455387155186188,.leaf 274877932319,.leaf 16397,.leaf 16415],.leaf 6917529306813981452,.leaf 274877932054,.leaf 16388,.leaf 16406]],.leaf 16406]]

private theorem g24p4check : Refuted g24p4rules [g24p4r3,g24p4r2,g24p4r4,g24p4r0,g24p4r1,g24p4r5,g24p4r6] :=
  Grid.certified _ _ g24p4tree (by decide +kernel)

theorem g24p4 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban f g24p4rules)
    (h3 : f 20 * D.e + (D.c * D.d + (D.a * (1-D.c) + (-1))) = 0)
    (h2 : f 17 * D.c + (f 15 * (1-D.c) + (D.a * D.e + (-1))) = 0)
    (h4 : f 26 * D.e + (f 25 * D.d + (D.c * (1-D.a) + (-1))) = 0)
    (h0 : f 5 * D.c + (f 3 * (1-D.c) + (f 2 * D.e + (D.a * (1-D.a) + (-1)))) = 0)
    (h1 : f 11 * D.c + (f 9 * (1-D.c) + (f 8 * D.e + (D.a * D.d + (-1)))) = 0)
    (h5 : f 40 * D.a + (f 37 * D.d + (f 36 * (1-D.a) + (D.c * D.e + (-1)))) = 0)
    (h6 : f 46 * D.a + (f 44 * D.e + (f 43 * D.d + (f 42 * (1-D.a) + (D.c * (1-D.c) + (-1))))) = 0)
    : False := by
  apply g24p4check D f hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (((D.rep_mcd.add (D.rep_mat.add D.rep_mI.neg)).init (f := f)).step D.rep_me (hf 20)).finish (by decide) h3
  · exact ((((D.rep_mae.add D.rep_mI.neg).init (f := f)).step D.rep_mt (hf 15)).step D.rep_mc (hf 17)).finish (by decide) h2
  · exact ((((D.rep_mcb.add D.rep_mI.neg).init (f := f)).step D.rep_md (hf 25)).step D.rep_me (hf 26)).finish (by decide) h4
  · exact (((((D.rep_mabL.add D.rep_mIL.neg).init (f := f)).step D.rep_meL (hf 2)).step D.rep_mtL (hf 3)).step D.rep_mcL (hf 5)).finish (by decide) h0
  · exact (((((D.rep_mad.add D.rep_mI.neg).init (f := f)).step D.rep_me (hf 8)).step D.rep_mt (hf 9)).step D.rep_mc (hf 11)).finish (by decide) h1
  · exact (((((D.rep_mce.add D.rep_mI.neg).init (f := f)).step D.rep_mb (hf 36)).step D.rep_md (hf 37)).step D.rep_ma (hf 40)).finish (by decide) h5
  · exact ((((((D.rep_mctH.add D.rep_mIH.neg).init (f := f)).step D.rep_mbH (hf 42)).step D.rep_mdH (hf 43)).step D.rep_meH (hf 44)).step D.rep_maH (hf 46)).finish (by decide) h6

end Letac.Grid
