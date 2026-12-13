module

public import Letac.GridTree

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

structure Vars extends Grid.Vars where
  g : ℝ
  hg : 0 < g ∧ g < 1

def Vars.base (D : Vars) := stack 36 D.toVars.base (1-D.g) D.g 1

theorem Vars.pos (D : Vars) (i : ℕ) : 0 < D.base i :=
  stack_pos D.toVars.pos (sub_pos.mpr D.hg.2) D.hg.1 zero_lt_one i

def word (a c : Sq) (d e g : Bool) := bit g 36 (Grid.word a c d e)

theorem Vars.word_ok (D : Vars) (a c : Sq) (d e g : Bool) :
    Enc D.base 128 (word a c d e g)
      ((if g then D.g else 1) * ((if e then D.e else 1) *
       ((if d then D.d else 1) * (c.value D.c * (a.value D.a * 1))))) :=
  (((((Grid.one.sq D.ha a).sq D.hc c).pair D.hd d).pair D.he e).pair D.hg g) _ (fun _ _ ↦ rfl)

def goodWide (x : ℤ) : Bool :=
  decide (0 ≤ x) && (x.toNat >>> 3072 == 0) && (x.toNat &&& mask 128 == 0)

theorem goodWide_sound {x : ℤ} (h : goodWide x = true) : Good x := by
  simp only [goodWide,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  refine ⟨h.1.1,fun i ↦ ?_⟩
  by_cases he : i < 128
  · have hh := congrArg (fun n : ℕ ↦ n.testBit (24*i+23)) h.2
    change (x.toNat &&& mask 128).testBit (24*i+23) = (0:ℕ).testBit (24*i+23) at hh
    rw [Nat.testBit_and,mask_bit _ _ he,Bool.and_true] at hh
    exact hh.trans (by simp)
  · have hh := congrArg (fun n : ℕ ↦ n.testBit (24*i+23-3072)) h.1.2
    change (x.toNat >>> 3072).testBit (24*i+23-3072) = (0:ℕ).testBit (24*i+23-3072) at hh
    rw [Nat.testBit_shiftRight,show 3072+(24*i+23-3072)=24*i+23 by omega] at hh
    exact hh.trans (by simp)


variable {v f : ℕ → ℝ} {a c b d : ℝ} {p q : Quad} {m n : ℕ} {i : ℕ} {row : List Pick}

/-- A literal records both a selected flag and an unselected one. -/
def literal (f : ℕ → ℝ) (i : ℕ) := if i%2 = 0 then f (i/2) else 1-f (i/2)

def choose (i : ℕ) (p : Quad) (row : List Pick) :=
  row.map (fun e ↦ (e.1, (2*i+1)::e.2)) ++ row.map (fun e ↦ (p.plus e.1, (2*i)::e.2))

theorem addChoice (h : Possible v a c (literal f) m row b) (g : Rep v a c n q d)
    (hi : f i = 0 ∨ f i = 1) :
    Possible v a c (literal f) (n+m) (choose i q row) (f i*d+b) := by
  obtain ⟨e,he,hr,hf⟩ := h
  rcases hi with h|h
  · rw [h,zero_mul,zero_add]
    have hn := Nat.le_add_left m n
    refine ⟨_,List.mem_append_left _ (List.mem_map_of_mem (f :=
      fun e : Pick ↦ (e.1,(2*i+1)::e.2)) he),
      ⟨hr.w.weaken hn,hr.x.weaken hn,hr.y.weaken hn,hr.z.weaken hn⟩,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · rw [literal,ite_eq_right (by omega),show (2*i+1)/2=i by omega,h,sub_zero]
    · exact hf _ hj
  · rw [h,one_mul]
    refine ⟨_,List.mem_append_right _ (List.mem_map_of_mem (f :=
      fun e : Pick ↦ (q.plus e.1,(2*i)::e.2)) he),g.add hr,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · rw [literal,ite_eq_left (by omega),show (2*i)/2=i by omega,h]
    · exact hf _ hj

def Agrees (v : ℕ → ℝ) (xs : List ℤ) : Prop := ∀ x ∈ xs, Enc v 1024 x 0

def Allowed (v : ℕ → ℝ) (f : ℕ → ℝ) (row : List Pick) : Prop :=
  ∃ e ∈ row, Agrees v e.1.list ∧ ∀ i ∈ e.2, f i = 1

theorem finish (h : Possible v a c f m row b) (hm : m ≤ 1024) (hb : b = 0) :
    Allowed v f row := by
  subst b
  obtain ⟨e,he,hr,hf⟩ := h
  refine ⟨e,he,?_,hf⟩
  intro z hz
  simp only [Quad.list,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact hr.w.weaken hm
  · simpa using hr.x.weaken hm
  · simpa using hr.y.weaken hm
  · simpa using hr.z.weaken hm

variable {xs : List ℤ}

theorem Agrees.atIndex (h : Agrees v xs) (i : ℕ) : Enc v 1024 (lookup xs i) 0 := by
  unfold lookup
  cases he : xs[i]? with
  | none => exact Enc.zero ..
  | some a => exact h a (List.mem_of_getElem? he)

def blend (xs : List ℤ) : ℕ → ℕ → ℤ × ℕ
  | 0,_ => (0,0)
  | n+1,x =>
    if x == 0 then (0,0) else
    let z := blend xs n (x / 16777216)
    (coeff x * lookup xs (x%128) + z.1, (x / 256 % 65536) + z.2)

theorem blend_sound (h : Agrees v xs) (n x : ℕ) :
    Enc v ((blend xs n x).2 * 1024) (blend xs n x).1 0 := by
  induction n generalizing x with
  | zero => exact .zero ..
  | succ n ih =>
    rw [blend]
    split
    · exact .zero ..
    · have he := Enc.mul (h.atIndex (x%128)) (coeff x)
      have hc : (coeff x).natAbs = x / 256 % 65536 := by
        by_cases hp : x % 256 < 128
        · exact congrArg Int.natAbs (show coeff x = Int.ofNat (x/256%65536) by simp only [coeff,hp,ite_true])
        · simp only [coeff,hp,ite_false,Int.natAbs_neg];rfl
      have hh := he.add (ih (x/16777216))
      rw [hc,mul_zero,zero_add,← Nat.add_mul] at hh
      exact hh

def checkMass (xs : List ℤ) (k : ℕ) : Bool :=
  let t := blend xs 64 (k/128)
  decide (t.2 < 8192) && goodWide (t.1 - (16777216 : ℤ)^(k%128))

theorem checkMass_sound (hv : ∀ i, 0 < v i) (h : Agrees v xs) {k : ℕ}
    (hk : checkMass xs k = true) : False := by
  simp only [checkMass,Bool.and_eq_true,decide_eq_true_eq] at hk
  have he := blend_sound h 64 (k/128)
  let j := k%128
  have hu : Enc (fun i ↦ v (i+j)) 1 1 (v j) := by
    have ht := Enc.step (v := fun i ↦ v (i+j)) (c := 1) (m := 1)
      (by decide) (by decide) (Enc.zero ..)
    simpa using ht
  have hd := (Enc.pad (v := v) j hu).mul (-1)
  simp only [mul_one] at hd
  have hh := he.add hd
  rw [neg_one_mul,← sub_eq_add_neg,Int.cast_neg,Int.cast_one,neg_one_mul,zero_add] at hh
  dsimp only [j] at hh
  have hn := hh.nonneg (by have := hk.1;norm_num;omega) (fun i ↦ (hv i).le) (goodWide_sound hk.2)
  exact (hv j).not_ge (neg_nonneg.mp hn)


def found (rs : Rules) (used : List ℕ) (i : ℕ) : Bool :=
  match rs[i]? with
  | some r => r.all used.contains
  | none => false

theorem found_sound {rs : Rules} {used : List ℕ} (h : Ban f rs)
    (hu : ∀ i ∈ used, f i = 1) (hb : found rs used i = true) : False := by
  unfold found at hb
  cases he : rs[i]? with
  | none => simp [he] at hb
  | some r =>
    rw [he] at hb
    exact h _ (List.mem_of_getElem? he) fun j hj ↦ hu j (by simpa using (List.all_eq_true.mp hb j hj))

variable {rs : Rules} {used : List ℕ}

def search (rs : Rules) : ℕ → List ℤ → List ℕ → List (List Pick) → Tree → Bool
  | 0,_,_,_,_ => false
  | _+1,xs,u,_,.leaf k => if k%2 == 0 then found rs u (k/2) else checkMass xs (k/2)
  | _+1,_,_,[],.split _ => false
  | n+1,xs,u,r::rows,.split ps =>
    align (fun e t ↦ search rs n (e.1.list ++ xs) (e.2 ++ u) rows t) r ps

theorem search_sound (hv : ∀ i, 0 < v i) (hb : Ban f rs) {n : ℕ} {xs : List ℤ}
    {rows : List (List Pick)} {t : Tree} (h : search rs n xs used rows t = true)
    (hx : Agrees v xs) (hu : ∀ i ∈ used, f i = 1)
    (ha : ∀ r ∈ rows, Allowed v f r) : False := by
  induction n generalizing xs used rows t with
  | zero => simp [search] at h
  | succ n ih =>
    cases t with
    | leaf k =>
      rw [search] at h
      split at h
      · exact found_sound hb hu h
      · exact checkMass_sound hv hx h
    | split ps =>
      cases rows with
      | nil => simp [search] at h
      | cons r rows =>
        obtain ⟨e,he,hz,hn⟩ := ha r (by simp)
        rw [search] at h
        obtain ⟨p,hp⟩ := align_sound h he
        apply ih hp
        · intro x hm
          exact (List.mem_append.mp hm).elim (hz x) (hx x)
        · intro i hi
          exact (List.mem_append.mp hi).elim (hn i) (hu i)
        · exact fun x hm ↦ ha _ (List.mem_cons_of_mem _ hm)

def Rejected (rs : Rules) (rows : List (List Pick)) : Prop :=
  ∀ (D : Vars) (f : ℕ → ℝ), Ban f rs → (∀ r ∈ rows, Allowed D.base f r) → False

theorem certify (rs : Rules) (rows : List (List Pick)) (t : Tree)
    (h : search rs 16 [] [] rows t = true) : Rejected rs rows :=
  fun D _ hb ha ↦ search_sound D.pos hb h (by simp [Agrees]) (by simp) ha


end Letac.Wide
