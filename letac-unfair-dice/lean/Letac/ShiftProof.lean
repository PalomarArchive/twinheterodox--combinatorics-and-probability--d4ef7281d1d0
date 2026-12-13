module

public import Letac.WideAtoms

@[expose] public section
noncomputable section
namespace Letac.Wide
open Grid Packed

variable {v f : ℕ → ℝ} {a c b d u : ℝ} {q : Quad} {m n : ℕ} {row : List Pick}

def free (p : Quad) (row : List Pick) :=
  row ++ row.map (fun e ↦ (p.plus e.1,e.2))

theorem addFree (h : Possible v a c f m row b) (g : Rep v a c n q d)
    (hi : u = 0 ∨ u = 1) :
    Possible v a c f (n+m) (free q row) (u*d+b) := by
  obtain ⟨e,he,hr,hf⟩ := h
  rcases hi with h|h
  · rw [h,zero_mul,zero_add]
    have hn := Nat.le_add_left m n
    exact ⟨e,List.mem_append_left _ he,⟨hr.w.weaken hn,hr.x.weaken hn,hr.y.weaken hn,
      hr.z.weaken hn⟩,hf⟩
  · rw [h,one_mul]
    exact ⟨_,List.mem_append_right _ (List.mem_map_of_mem (f :=
      fun e : Pick ↦ (q.plus e.1,e.2)) he),g.add hr,hf⟩

/-- A family of already fixed indicator values. -/
def Holds (f : ℕ → ℝ) (xs : List ℕ) := ∀ i ∈ xs, literal f i = 1

def someCase (f : ℕ → ℝ) (r : Rules) := ∃ x ∈ r, Holds f x

def Template (f : ℕ → ℝ) (p : List Rules) := (∀ r ∈ p, someCase f r) → False

structure Shift where
  need : List ℕ
  aliases : Rules
  masses : List Pick

def Applies (v f : ℕ → ℝ) (s : Shift) :=
  Holds f s.need → someCase f s.aliases ∨ Allowed v (literal f) s.masses

def flip (i : ℕ) := if i%2 = 0 then i+1 else i-1

theorem flip_opp (f : ℕ → ℝ) (i : ℕ) : literal f (flip i) = 1 - literal f i := by
  by_cases h : i%2=0
  · simp [literal,flip,h,show (i+1)%2≠0 by omega,show (i+1)/2=i/2 by omega]
  · simp [literal,flip,h,show (i-1)%2=0 by omega,show (i-1)/2=i/2 by omega]

def bitmap : List ℕ → ℕ
  | [] => 0
  | i::is => (1 <<< i) ||| bitmap is

theorem bitmap_bit (xs : List ℕ) (i : ℕ) : (bitmap xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [bitmap]
  | cons a xs ih =>
    simp only [bitmap,Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    rw [eq_comm (a := a)]

def clash (bits : ℕ) (xs : List ℕ) := xs.any fun i ↦ bits.testBit (flip i)
def within (bits : ℕ) (xs : List ℕ) := xs.all fun i ↦ bits.testBit i

variable {xs ys : List ℕ}

theorem no_clash (h : Holds f xs) (g : Holds f ys) : clash (bitmap xs) ys = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨i,hi,hb⟩ := List.any_eq_true.mp he
  have h' := h (flip i) ((bitmap_bit _ _).mp hb)
  rw [flip_opp,g i hi] at h'
  norm_num at h'

theorem holds_of_within (h : Holds f xs) (hb : within (bitmap xs) ys = true) : Holds f ys :=
  fun i hi ↦ h i ((bitmap_bit _ _).mp (List.all_eq_true.mp hb i hi))

def extract (bits : ℕ) (ps : List Pick) : List ℤ :=
  match ps.filter (fun e ↦ !clash bits e.2) with
  | [e] => e.1.list
  | _ => []

theorem extract_ok (h : Holds f xs) (g : Allowed v (literal f) row) :
    Agrees v (extract (bitmap xs) row) := by
  obtain ⟨e,he,ha,hf⟩ := g
  have hs : e ∈ row.filter (fun e ↦ !clash (bitmap xs) e.2) :=
    List.mem_filter.mpr ⟨he,by simp [no_clash h hf]⟩
  unfold extract
  split
  · rename_i a heq
    rw [heq,List.mem_singleton] at hs
    exact hs ▸ ha
  · simp [Agrees]

def gather (bits : ℕ) (rows : List (List Pick)) := rows.flatMap (extract bits)

theorem gather_ok {rows : List (List Pick)} (h : Holds f xs)
    (ha : ∀ r ∈ rows, Allowed v (literal f) r) : Agrees v (gather (bitmap xs) rows) := by
  intro z hz
  obtain ⟨r,hr,he⟩ := List.mem_flatMap.mp hz
  exact extract_ok h (ha r hr) z he

def refute : List ℤ → List Pick → List ℕ → Bool
  | _,[],_ => true
  | _,_::_,[] => false
  | zs,e::ps,k::ks => checkMass (e.1.list ++ zs) k && refute zs ps ks

theorem refute_ok {zs : List ℤ} {ks : List ℕ} (hv : ∀ i, 0 < v i)
    (g : Agrees v zs) (h : Allowed v f row) (he : refute zs row ks = true) : False := by
  induction row generalizing ks with
  | nil => simp [Allowed] at h
  | cons e es ih =>
    cases ks with
    | nil => simp [refute] at he
    | cons k ks =>
      rw [refute,Bool.and_eq_true] at he
      obtain ⟨p,hp,ha,hf⟩ := h
      rcases List.mem_cons.mp hp with rfl|ht
      · exact checkMass_sound hv (fun x hx ↦ (List.mem_append.mp hx).elim (ha x) (g x)) he.1
      · exact ih ⟨_,ht,ha,hf⟩ he.2

structure Atlas where
  base : List (List Pick)
  direct : Rules
  patterns : List (List Rules)
  shifts : List Shift

def Valid (v f : ℕ → ℝ) (a : Atlas) :=
  (∀ r ∈ a.base, Allowed v (literal f) r) ∧ Ban (literal f) a.direct ∧
  (∀ p ∈ a.patterns, Template f p) ∧ ∀ s ∈ a.shifts, Applies v f s

inductive Step where
  | direct (i : ℕ)
  | pattern (i : ℕ)
  | shift (i : ℕ) (ks : List ℕ)

def test (a : Atlas) (xs : List ℕ) (st : Step) : Bool :=
  let b := bitmap xs
  match st with
  | .direct i => found a.direct xs i
  | .pattern i =>
    match a.patterns[i]? with
    | some p => p.all fun r ↦ r.any (within b)
    | none => false
  | .shift i ks =>
    match a.shifts[i]? with
    | some s => within b s.need && s.aliases.all (clash b) && refute (gather b a.base) s.masses ks
    | none => false

theorem test_ok {a : Atlas} (hv : ∀ i, 0 < v i) (h : Valid v f a) (hu : Holds f xs)
    {st : Step} (he : test a xs st = true) : False := by
  cases st with
  | direct i => exact found_sound h.2.1 hu he
  | pattern i =>
    cases hi : a.patterns[i]? with
    | none => simp [test,hi] at he
    | some p =>
      simp only [test,hi] at he
      apply h.2.2.1 p (List.mem_of_getElem? hi)
      intro r hr
      obtain ⟨y,hy,hb⟩ := List.any_eq_true.mp (List.all_eq_true.mp he r hr)
      exact ⟨y,hy,holds_of_within hu hb⟩
  | shift i ks =>
    cases hi : a.shifts[i]? with
    | none => simp [test,hi] at he
    | some s =>
      simp only [test,hi,Bool.and_eq_true] at he
      rcases h.2.2.2 s (List.mem_of_getElem? hi) (holds_of_within hu he.1.1) with ha|ha
      · obtain ⟨y,hy,hh⟩ := ha
        have := List.all_eq_true.mp he.1.2 y hy
        rw [no_clash hu hh] at this
        contradiction
      · exact refute_ok hv (gather_ok hu h.1) ha he.2

def sweep (a : Atlas) : Rules → List Step → Bool
  | [],_ => true
  | _::_,[] => false
  | x::xs,t::ts => test a x t && sweep a xs ts

theorem sweep_ok {a : Atlas} (hv : ∀ i, 0 < v i) (h : Valid v f a)
    {rs : Rules} {st : List Step} (he : sweep a rs st = true) : Ban (literal f) rs := by
  induction rs generalizing st with
  | nil => simp [Ban]
  | cons r rs ih =>
    cases st with
    | nil => simp [sweep] at he
    | cons t st =>
      rw [sweep,Bool.and_eq_true] at he
      intro s hs hu
      rcases List.mem_cons.mp hs with rfl|hs
      · exact test_ok hv h hu he.1
      · exact ih he.2 s hs hu

end Letac.Wide
