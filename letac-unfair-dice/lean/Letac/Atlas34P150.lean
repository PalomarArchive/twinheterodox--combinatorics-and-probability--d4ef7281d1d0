module

public import Letac.ShiftProof
public import Letac.Mass34P150

@[expose] public section
noncomputable section
namespace Letac.Wide
open Grid Packed

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

def w34p150s0 : Shift :=
  ⟨[154, 98], [],
    (free mc (free md (free ma (free mb [((Quad.plus mg (Quad.plus me (Quad.opposite mI))),[])]))))⟩

def w34p150s1 : Shift :=
  ⟨[100, 58], [],
    (free ma (free mg (free me [((Quad.plus mt (Quad.plus mb (Quad.opposite mI))),[])])))⟩

def w34p150direct : Rules := [[58, 117],
    [5, 62],
    [18, 35],
    [24, 41],
    [26, 114],
    [10, 69],
    [12, 98],
    [62, 106],
    [68, 98],
    [68, 100],
    [59, 116],
    [4, 63],
    [26, 62, 116],
    [12, 100],
    [34, 106],
    [19, 34],
    [101, 158],
    [34, 162],
    [107, 164],
    [100, 159],
    [26, 100],
    [68, 114, 116],
    [40, 114],
    [40, 116]]

def w34p150atlas : Atlas :=
  ⟨[w34p150r7,w34p150r1,w34p150r0,w34p150r5,w34p150r4,w34p150r6,w34p150r2,w34p150r3],w34p150direct,[],[w34p150s0,w34p150s1]⟩

private def w34p150steps : List Step :=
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
    .shift 0 [551903347715, 18446744915523194042, 549755864598, 32826, 549755864095, 18446744915523194051, 549755864607, 32835, 549755864086, 549755866134, 9259401383629605946, 32826, 549755864095, 18446744934850546755, 9259401383629605955, 32835],
    .direct 16,
    .direct 17,
    .direct 18,
    .direct 19,
    .shift 1 [413313548487704929459455247571726424742205334984607610327945672180098712070061844623505053007859743, 549755865603, 549755864579, 549755864598, 32769, 32790, 32808, 32826],
    .direct 20,
    .direct 21,
    .direct 22,
    .direct 23]

theorem w34p150ban (D : Vars) (f : ℕ → ℝ) (h : Valid D.base f w34p150atlas) :
    Ban (literal f) w34p150rules :=
  sweep_ok (st := w34p150steps) D.pos h (by decide +kernel)

theorem w34p150end (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1)
    (hd : Ban (literal f) w34p150direct)
    (hp : ∀ p ∈ [], Template f p)
    (hs : ∀ s ∈ [w34p150s0,w34p150s1], Applies D.base f s)
    (h7 : f 82 * D.d + (f 81 * D.a + (f 79 * D.g + (f 78 * D.e + (f 77 * (1-D.a) + (D.c * (1-D.c) + (-1)))))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1))))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 2 * D.g + (D.a * (1-D.a) + (-1))))) = 0)
    (h5 : f 53 * D.a + (f 50 * D.e + (f 49 * (1-D.a) + (D.c * D.g + (D.d * (1-D.c) + (-1))))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 29 * D.e + (D.d * (1-D.a) + (-1)))) = 0)
    (h6 : f 58 * D.g + (f 57 * D.e + (D.c * (1-D.a) + (-1))) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (D.d * D.e + (D.a * D.g + (-1)))) = 0)
    (h3 : D.c * D.e + (D.d * D.g + (D.a * (1-D.c) + (-1))) = 0)
    : False := by
  have ha : ∀ r ∈ [w34p150r7,w34p150r1,w34p150r0,w34p150r5,w34p150r4,w34p150r6,w34p150r2,w34p150r3], Allowed D.base (literal f) r := by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact finish (addChoice (addChoice (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 77)) D.rep_meH (hf 78)) D.rep_mgH (hf 79)) D.rep_maH (hf 81)) D.rep_mdH (hf 82)) (by decide) h7
    · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1
    · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_mgL (hf 2)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0
    · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_ma (hf 53)) (by decide) h5
    · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
    · exact finish (addChoice (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 57)) D.rep_mg (hf 58)) (by decide) h6
    · exact finish (addChoice (addChoice ((D.rep_mde.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
    · exact finish ((D.rep_mce.add (D.rep_mdg.add (D.rep_mat.add D.rep_mI.neg))).init (f := literal f)) (by decide) h3
  exact w34p150 D f hf (w34p150ban D f ⟨ha,hd,hp,hs⟩) h3 h2 h6 h4 h5 h0 h1 h7

end Letac.Wide
