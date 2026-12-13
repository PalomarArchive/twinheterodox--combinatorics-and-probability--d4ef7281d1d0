module

public import Letac.ShiftProof
public import Letac.Mass34P92

@[expose] public section
noncomputable section
namespace Letac.Wide
open Grid Packed

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

def w34p92s0 : Shift :=
  ⟨[44, 2], [],
    (free mc (free mg (free me [((Quad.plus mt (Quad.plus mb (Quad.opposite mI))),[])])))⟩

def w34p92s1 : Shift :=
  ⟨[20, 6], [],
    (free mc (free md (free ma (free mt [((Quad.plus mg (Quad.plus me (Quad.opposite mI))),[])]))))⟩

def w34p92direct : Rules := [[44, 103],
    [85, 142],
    [18, 148],
    [93, 150],
    [18, 106],
    [99, 156],
    [20, 162],
    [107, 164],
    [44, 98, 148],
    [20, 106],
    [84, 143],
    [98, 157],
    [3, 18],
    [10, 27],
    [12, 84],
    [18, 162],
    [2, 19],
    [26, 84],
    [44, 92],
    [46, 148],
    [45, 102],
    [26, 98],
    [46, 92]]

def w34p92atlas : Atlas :=
  ⟨[w34p92r0,w34p92r7,w34p92r6,w34p92r5,w34p92r1,w34p92r4,w34p92r3,w34p92r2],w34p92direct,[],[w34p92s0,w34p92s1]⟩

private def w34p92steps : List Step :=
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
    .shift 0 [40868037674881306102149789817559686159552339952479909391817047727037748877684449609852801073, 549755864065, 549755865089, 549755864616, 32771, 32790, 32808, 32826],
    .direct 13,
    .direct 14,
    .direct 15,
    .direct 16,
    .shift 1 [68804960534521764043094266136081468367192878355476138058593986279384883751666029143407913510312693375193137, 549755864613, 549755864616, 9259401383629606458, 549755864625, 549755864625, 549755864625, 549755864625, 549755864616, 32826, 9259401383629606970, 32826, 549755864625, 32835, 9259401383629606979, 32835],
    .direct 17,
    .direct 18,
    .direct 19,
    .direct 20,
    .direct 21,
    .direct 22]

theorem w34p92ban (D : Vars) (f : ℕ → ℝ) (h : Valid D.base f w34p92atlas) :
    Ban (literal f) w34p92rules :=
  sweep_ok (st := w34p92steps) D.pos h (by decide +kernel)

theorem w34p92end (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1)
    (hd : Ban (literal f) w34p92direct)
    (hp : ∀ p ∈ [], Template f p)
    (hs : ∀ s ∈ [w34p92s0,w34p92s1], Applies D.base f s)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 2 * D.g + (f 1 * D.e + (D.a * (1-D.a) + (-1)))))) = 0)
    (h7 : f 82 * D.d + (f 81 * D.a + (f 78 * D.e + (f 77 * (1-D.a) + (D.c * (1-D.c) + (-1))))) = 0)
    (h6 : f 75 * D.d + (f 74 * D.a + (f 71 * D.e + (f 70 * (1-D.a) + (D.c * D.g + (-1))))) = 0)
    (h5 : f 53 * D.a + (f 51 * D.g + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (f 9 * D.g + (D.d * (1-D.a) + (D.a * D.e + (-1))))) = 0)
    (h4 : f 46 * D.a + (f 42 * (1-D.a) + (D.c * D.e + (D.d * D.g + (-1)))) = 0)
    (h3 : f 23 * D.g + (f 22 * D.e + (D.a * (1-D.c) + (-1))) = 0)
    (h2 : D.c * (1-D.a) + (D.d * D.e + (D.a * D.g + (-1))) = 0)
    : False := by
  have ha : ∀ r ∈ [w34p92r0,w34p92r7,w34p92r6,w34p92r5,w34p92r1,w34p92r4,w34p92r3,w34p92r2], Allowed D.base (literal f) r := by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact finish (addChoice (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_meL (hf 1)) D.rep_mgL (hf 2)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0
    · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 77)) D.rep_meH (hf 78)) D.rep_maH (hf 81)) D.rep_mdH (hf 82)) (by decide) h7
    · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_me (hf 71)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h6
    · exact finish (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_mg (hf 51)) D.rep_ma (hf 53)) (by decide) h5
    · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
    · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 42)) D.rep_ma (hf 46)) (by decide) h4
    · exact finish (addChoice (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 22)) D.rep_mg (hf 23)) (by decide) h3
    · exact finish ((D.rep_mcb.add (D.rep_mde.add (D.rep_mag.add D.rep_mI.neg))).init (f := literal f)) (by decide) h2
  exact w34p92 D f hf (w34p92ban D f ⟨ha,hd,hp,hs⟩) h2 h3 h4 h1 h5 h6 h7 h0

end Letac.Wide
