module

public import Letac.Linear

@[expose] public section
noncomputable section
namespace Letac.Packed

/-- Each candidate equation can carry one further disjunction. -/
abbrev Clause := List (ℤ × List ℤ)

def plain (xs : List ℤ) : Clause := xs.map (fun x ↦ (x,[]))

variable {w : ℕ} (s : Basis w)

def Sat (g : Clause) : Prop :=
  ∃ e ∈ g, Zero s e.1 ∧ (e.2 = [] ∨ ∃ t ∈ e.2, Zero s t)

def push (g : List Clause) (xs : List ℤ) :=
  match xs with
  | [] => g
  | _::_ => g ++ [plain xs]

theorem push_sat {g : List Clause} {xs : List ℤ} (hs : ∀ t ∈ g, Sat s t)
    (he : xs = [] ∨ ∃ t ∈ xs, Zero s t) : ∀ t ∈ push g xs, Sat s t := by
  cases xs with
  | nil => exact hs
  | cons a l =>
    intro t ht
    rw [push,List.mem_append,List.mem_singleton] at ht
    rcases ht with hg|rfl
    · exact hs _ hg
    · obtain ⟨z,hz,h⟩ := he.resolve_left (List.cons_ne_nil _ _)
      exact ⟨(z,[]),List.mem_map.mpr ⟨z,hz,rfl⟩,h,Or.inl rfl⟩

inductive Tree where
  | leaf (key : ℕ)
  | split (children : List Tree)

def matched (f : ℤ × List ℤ → Tree → Bool) : Clause → List Tree → Bool
  | [], _ => true
  | _::_, [] => false
  | e::g, p::ps => f e p && matched f g ps

theorem matched_sound {f : ℤ × List ℤ → Tree → Bool} {g : Clause} {ps : List Tree}
    (h : matched f g ps = true) {e : ℤ × List ℤ} (he : e ∈ g) : ∃ p, f e p = true := by
  induction g generalizing ps with
  | nil => simp at he
  | cons a l ih =>
    cases ps with
    | nil => simp [matched] at h
    | cons p ps =>
      rw [matched,Bool.and_eq_true] at h
      rcases List.mem_cons.mp he with rfl|hm
      · exact ⟨p,h.1⟩
      · exact ih h.2 hm

def verify (w : ℕ) : ℕ → List ℤ → List Clause → Tree → Bool
  | 0, _, _, _ => false
  | _+1, xs, _, .leaf k => check w xs k
  | _+1, _, [], .split _ => false
  | n+1, xs, g::gs, .split ps =>
      matched (fun e p ↦ verify w n (e.1::xs) (push gs e.2) p) g ps

theorem verify_sound {n : ℕ} {xs : List ℤ} {gs : List Clause} {p : Tree}
    (h : verify w n xs gs p = true) (hx : Holds s xs)
    (hg : ∀ t ∈ gs, Sat s t) : False := by
  induction n generalizing xs gs p with
  | zero => simp [verify] at h
  | succ n ih =>
    cases p with
    | leaf k => exact check_sound s hx (key := k) h
    | split ps =>
      cases gs with
      | nil => simp [verify] at h
      | cons g gs =>
        obtain ⟨e,he,hz,he'⟩ := hg g (by simp)
        rw [verify] at h
        obtain ⟨p,hp⟩ := matched_sound h he
        apply ih hp
        · intro x h'
          rcases List.mem_cons.mp h' with rfl|hm
          · exact hz
          · exact hx x hm
        · exact push_sat s (fun t ht ↦ hg t (List.mem_cons_of_mem _ ht)) he'

end Letac.Packed
