module

public import Letac.ShiftProof
public import Letac.Mass25P21

@[expose] public section
noncomputable section
namespace Letac.Wide
open Grid Packed

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

def w25p21s0 : Shift :=
  ⟨[44, 2], [],
    (free ma (free mt (free me (free md [((Quad.plus mg (Quad.plus mb (Quad.opposite mI))),[])]))))⟩

def w25p21s1 : Shift :=
  ⟨[44, 72], [],
    (free ma (free mt (free mg (free md [((Quad.plus me (Quad.plus mb (Quad.opposite mI))),[])]))))⟩

def w25p21direct : Rules := [[18, 35],
    [26, 72],
    [3, 74],
    [4, 77],
    [12, 112],
    [45, 116],
    [26, 114],
    [20, 122],
    [5, 76],
    [2, 75],
    [62, 122],
    [26, 58, 62],
    [44, 117],
    [12, 44],
    [26, 44],
    [19, 34],
    [34, 122],
    [60, 133],
    [59, 130],
    [34, 136],
    [8, 136],
    [58, 131],
    [22, 136],
    [61, 132]]

def w25p21atlas : Atlas :=
  ⟨[w25p21r7,w25p21r0,w25p21r6,w25p21r1,w25p21r5,w25p21r4,w25p21r3,w25p21r2],w25p21direct,[],[w25p21s0,w25p21s1]⟩

private def w25p21steps : List Step :=
  [.direct 0,
    .direct 1,
    .direct 2,
    .direct 3,
    .direct 4,
    .direct 5,
    .direct 6,
    .direct 7,
    .direct 8,
    .direct 9,
    .direct 10,
    .direct 11,
    .direct 12,
    .direct 13,
    .direct 14,
    .direct 15,
    .direct 16,
    .direct 17,
    .direct 18,
    .shift 0 [1468384581779910463053470400512758686719564700179923696288647978640547944416258608644, 43896427939090930992101084228187425115521, 9259401383629637160, 549755865649, 12355746028982113600748810305235587214275861492682231845, 549755864366, 549755864616, 549755864625, 32808, 32817, 32826, 32835, 32808, 32817, 32826, 32835],
    .direct 19,
    .shift 0 [4785678978425243401939518608776837242299446757628591904485342986898878441215826456988086304021467176, 155346981835682748320222465, 9259401383629637160, 549755865649, 2921591946594903673803681622175089113201249925984097145598944001908037291667907186727, 5192297093670913738922495429365296, 549755864616, 549755864625, 32808, 32817, 32826, 32835, 32808, 32817, 32826, 32835],
    .direct 20,
    .shift 0 [1098980788717806193948473234384079875905857573169, 87522548292398336072739660194538485685002962435866391439836426236222928638256, 549755865640, 549755865649, 2439719143684866028665643651486622178541347201891490116369907358232602007757446499889, 208098501299359110939980370318963314674113628777193848141024944, 549755864616, 9223372904438221873, 32808, 32817, 32826, 155951439989688564346571825, 32808, 32817, 155951439953660317083454513, 32835],
    .shift 1 [554050831619, 551903348740, 9259401383629637160, 549755864113, 2626572198415419577235052160928772, 549755866125, 549755864616, 549755864625, 32790, 32799, 32826, 32835, 32790, 32799, 32826, 32835],
    .direct 21,
    .direct 22,
    .shift 0 [162714968774219325775610671272677080356248965215611307682132469247013527875079810539491043893821556794474999740011074355044864016, 385687075497275652031410022569716243693692406745816697501650030155441101382803346762352917895314711905493017792552, 207295032277229615802079571553615347221052561285204987235831985, 549755864625, 308730050492932432959635482913556026017819080433663381070116750915353371147977250155738052852252077067699310661672, 154742514314189423895432497, 549755864616, 549755864625, 32808, 32817, 32826, 32835, 32808, 32817, 32826, 32835],
    .direct 23,
    .shift 1 [554050831619, 551903348740, 733605401163153245412062853186011652933338303537, 549755864625, 825162698082738266223816912911156326754555917433120999633654056, 549755865101, 549755864104, 549755864625, 32790, 32799, 32826, 32835, 32790, 32799, 32826, 32835]]

theorem w25p21ban (D : Vars) (f : ℕ → ℝ) (h : Valid D.base f w25p21atlas) :
    Ban (literal f) w25p21rules :=
  sweep_ok (st := w25p21steps) D.pos h (by decide +kernel)

theorem w25p21end (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1)
    (hd : Ban (literal f) w25p21direct)
    (hp : ∀ p ∈ [], Template f p)
    (hs : ∀ s ∈ [w25p21s0,w25p21s1], Applies D.base f s)
    (h7 : f 68 * D.a + (f 66 * D.g + (f 65 * D.e + (f 64 * D.d + (f 63 * (1-D.a) + (D.c * (1-D.c) + (-1)))))) = 0)
    (h0 : f 6 * D.c + (f 4 * (1-D.c) + (f 3 * D.g + (f 2 * D.e + (f 1 * D.d + (D.a * (1-D.a) + (-1)))))) = 0)
    (h6 : f 61 * D.a + (f 58 * D.e + (f 57 * D.d + (f 56 * (1-D.a) + (D.c * D.g + (-1))))) = 0)
    (h1 : f 13 * D.c + (f 11 * (1-D.c) + (f 10 * D.g + (f 9 * D.e + (D.a * D.d + (-1))))) = 0)
    (h5 : f 38 * D.g + (f 37 * D.e + (f 36 * D.d + (D.c * (1-D.a) + (-1)))) = 0)
    (h4 : f 31 * D.g + (f 30 * D.e + (f 29 * D.d + (D.a * (1-D.c) + (-1)))) = 0)
    (h3 : f 22 * D.d + (D.c * D.e + (D.a * D.g + (-1))) = 0)
    (h2 : f 17 * D.g + (D.c * D.d + (D.a * D.e + (-1))) = 0)
    : False := by
  have ha : ∀ r ∈ [w25p21r7,w25p21r0,w25p21r6,w25p21r1,w25p21r5,w25p21r4,w25p21r3,w25p21r2], Allowed D.base (literal f) r := by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact finish (addChoice (addChoice (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 63)) D.rep_mdH (hf 64)) D.rep_meH (hf 65)) D.rep_mgH (hf 66)) D.rep_maH (hf 68)) (by decide) h7
    · exact finish (addChoice (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_mdL (hf 1)) D.rep_meL (hf 2)) D.rep_mgL (hf 3)) D.rep_mtL (hf 4)) D.rep_mcL (hf 6)) (by decide) h0
    · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 56)) D.rep_md (hf 57)) D.rep_me (hf 58)) D.rep_ma (hf 61)) (by decide) h6
    · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mad.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 9)) D.rep_mg (hf 10)) D.rep_mt (hf 11)) D.rep_mc (hf 13)) (by decide) h1
    · exact finish (addChoice (addChoice (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_md (hf 36)) D.rep_me (hf 37)) D.rep_mg (hf 38)) (by decide) h5
    · exact finish (addChoice (addChoice (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_md (hf 29)) D.rep_me (hf 30)) D.rep_mg (hf 31)) (by decide) h4
    · exact finish (addChoice ((D.rep_mce.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 22)) (by decide) h3
    · exact finish (addChoice ((D.rep_mcd.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 17)) (by decide) h2
  exact w25p21 D f hf (w25p21ban D f ⟨ha,hd,hp,hs⟩) h2 h3 h4 h5 h1 h6 h0 h7

end Letac.Wide
