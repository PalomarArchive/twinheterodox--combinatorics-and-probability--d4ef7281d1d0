module

public import Letac.Mesh

@[expose] public section
noncomputable section
namespace Letac.Grid
open Packed

abbrev Rules := List (List ℕ)

def Ban (f : ℕ → ℝ) (rules : Rules) : Prop :=
  ∀ r ∈ rules, (∀ i ∈ r, f i = 1) → False

def blocked (rs : Rules) (used : List ℕ) := rs.any (fun r ↦ r.all used.contains)

variable {v f : ℕ → ℝ} {rs : Rules} {used : List ℕ}

theorem blocked_sound (h : Ban f rs) (hu : ∀ i ∈ used, f i = 1) (hb : blocked rs used = true) :
    False := by
  obtain ⟨r,hr,ha⟩ := List.any_eq_true.mp hb
  exact h r hr fun i hi ↦ hu i (by simpa using (List.all_eq_true.mp ha i hi))

def align (g : Pick → Tree → Bool) : List Pick → List Tree → Bool
  | [], _ => true
  | _::_, [] => false
  | e::es,p::ps => g e p && align g es ps

theorem align_sound {g : Pick → Tree → Bool} {es : List Pick} {ps : List Tree}
    (h : align g es ps = true) {e : Pick} (he : e ∈ es) : ∃ p, g e p = true := by
  induction es generalizing ps with
  | nil => simp at he
  | cons a l ih =>
    cases ps with
    | nil => simp [align] at h
    | cons p ps =>
      rw [align,Bool.and_eq_true] at h
      rcases List.mem_cons.mp he with rfl|ht
      · exact ⟨p,h.1⟩
      · exact ih h.2 ht

def search (rs : Rules) : ℕ → List ℤ → List ℕ → List (List Pick) → Tree → Bool
  | 0,_,_,_,_ => false
  | _+1,xs,u,_,.leaf k => if k == 0 then blocked rs u else checkMass xs k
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
      · exact blocked_sound hb hu h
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

def Refuted (rs : Rules) (rows : List (List Pick)) : Prop :=
  ∀ (D : Vars) (f : ℕ → ℝ), Ban f rs → (∀ r ∈ rows, Allowed D.base f r) → False

theorem certified (rs : Rules) (rows : List (List Pick)) (t : Tree)
    (h : search rs 16 [] [] rows t = true) : Refuted rs rows :=
  fun D _ hb ha ↦ search_sound D.pos hb h (by simp [Agrees]) (by simp) ha

theorem separate {A B : Die} (h : uniform A B) {u v i j : ℤ}
    (hi : i ∈ A.light) (hj : j ∈ B.light) (he : u+v=i+j)
    (ha : A.indicator u = 1) (hb : B.indicator v = 1) : False := by
  obtain ⟨hu,hu'⟩ := Die.indicator_one ha
  obtain ⟨hv,hv'⟩ := Die.indicator_one hb
  have hs := h.unique (mem_pairs.mpr ⟨hu,hv,he⟩) hu' hv'
  have hp : (i,j) ∈ pairs A B (i+j) :=
    mem_pairs.mpr ⟨(Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hj).1,rfl⟩
  rw [hs,Finset.mem_singleton,Prod.mk.injEq] at hp
  exact hu' (hp.1 ▸ hi)

end Letac.Grid

