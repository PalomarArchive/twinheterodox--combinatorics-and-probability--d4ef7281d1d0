module

public import Letac.WideAtoms

@[expose] public section
namespace Letac.Wide
open Packed Grid

/-- Splitting a certificate at a row permits checking each subtree separately. -/
def Cut (rs : Rules) (xs : List ℤ) (u : List ℕ) (rows : List (List Pick)) : Prop :=
  ∀ (D : Vars) (f : ℕ → ℝ), Ban f rs → Agrees D.base xs → (∀ i ∈ u, f i = 1) →
    (∀ r ∈ rows, Allowed D.base f r) → False

variable {rs : Rules} {xs : List ℤ} {u : List ℕ} {rows : List (List Pick)} {r : List Pick}

theorem Cut.check (t : Tree) (h : search rs 16 xs u rows t = true) : Cut rs xs u rows :=
  fun D _ hb hx hu ha ↦ search_sound D.pos hb h hx hu ha

theorem Cut.nil : Cut rs xs u ([]::rows) := by
  intro D f _ _ _ h
  obtain ⟨_,he,_⟩ := h [] (by simp)
  contradiction

theorem Cut.cons {e : Pick}
    (h : Cut rs (e.1.list ++ xs) (e.2 ++ u) rows)
    (g : Cut rs xs u (r::rows)) : Cut rs xs u ((e::r)::rows) := by
  intro D f hb hx hu hr
  obtain ⟨p,hp,hz,hf⟩ := hr (e::r) List.mem_cons_self
  have ha : ∀ q ∈ rows, Allowed D.base f q := fun q hq ↦ hr q (List.mem_cons_of_mem _ hq)
  rcases List.mem_cons.mp hp with rfl|hp
  · exact h D f hb (fun x hm ↦ (List.mem_append.mp hm).elim (hz x) (hx x))
      (fun i hi ↦ (List.mem_append.mp hi).elim (hf i) (hu i)) ha
  · apply g D f hb hx hu
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨p,hp,hz,hf⟩
    · exact ha t ht

theorem Cut.reject (h : Cut rs [] [] rows) : Rejected rs rows :=
  fun D f hb ha ↦ h D f hb (by simp [Agrees]) (by simp) ha

def atPick (r : List Pick) (j : ℕ) : Pick := r[j]?.getD (⟨0,0,0,0⟩,[])

end Letac.Wide
