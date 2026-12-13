module

public import LetacValues.Steps

@[expose] public section
noncomputable section
namespace Letac.Steps
open Finset Relation
variable {D Y : Finset ℤ} {x y z d : ℤ}

def edge (D Y : Finset ℤ) (i j : ℤ) := i ∈ Y ∧ j ∈ Y ∧ j-i ∈ D

/-- Follow a translate of the path until it joins the original path.
If the paths do not meet, the full translate lies in the set. -/
theorem follow (cl : closed D Y) (hd : d ∈ D) (hy : x+d ∈ Y)
    (path : TransGen (edge D Y) x z) :
    ReflTransGen (edge D Y) (x+d) z ∨ TransGen (edge D Y) (x+d) (z+d) := by
  have extend {i j} (hi : i+d ∈ Y) (e : edge D Y i j) (hn : i+d ≠ j) :
      edge D Y (i+d) (j+d) := by
    refine ⟨hi,cl (j+d) d (j-i) hd e.2.2 (by omega) ?_ ?_,?_⟩
    · simpa using e.2.1
    · rwa [show j+d-(j-i)=i+d by omega]
    · simpa using e.2.2
  induction path with
  | @single z h =>
    by_cases he : x+d=z
    · exact Or.inl (he ▸ ReflTransGen.refl)
    · exact Or.inr (.single (extend hy h he))
  | @tail y z path h ih =>
    rcases ih with done|shift
    · exact Or.inl (done.tail h)
    by_cases he : y+d=z
    · exact Or.inl (he ▸ shift.to_reflTransGen)
    have hm : y+d ∈ Y := by
      cases shift with
      | single e => exact e.2.1
      | tail _ e => exact e.2.1
    exact Or.inr (shift.tail (extend hm h he))

theorem propagate (cl : closed D Y) (cy : TransGen (edge D Y) x x)
    (e : edge D Y x y) : TransGen (edge D Y) y y := by
  have he : x+(y-x)=y := by omega
  have h := follow cl e.2.2 (by rw [he];exact e.2.1) cy
  rw [he] at h
  rcases h with h|h
  · exact TransGen.tail' h e
  · exact h

theorem cycle (cl : closed D Y) (pre : ∀ y ∈ Y, ∃ d ∈ D, y-d ∈ Y) (hx : x ∈ Y) :
    TransGen (edge D Y) x x := by
  classical
  by_contra bad
  let F := Y.filter (fun i ↦ ¬ TransGen (edge D Y) i i)
  let reach := fun i ↦ Y.filter (ReflTransGen (edge D Y) i)
  obtain ⟨i,hi,hmax⟩ := F.exists_max_image (fun j ↦ (reach j).card) ⟨x,mem_filter.mpr ⟨hx,bad⟩⟩
  obtain ⟨hi,hn⟩ := mem_filter.mp hi
  obtain ⟨d,hd,hj⟩ := pre i hi
  have e : edge D Y (i-d) i := ⟨hj,hi,by rwa [show i-(i-d)=d by omega]⟩
  have hf : i-d ∈ F := mem_filter.mpr ⟨hj,fun c ↦ hn (propagate cl c e)⟩
  apply (hmax (i-d) hf).not_gt
  apply card_lt_card
  refine ⟨?_,?_⟩
  · intro k hk
    obtain ⟨hk,hr⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hk,.head e hr⟩
  · intro sub
    have hp : i-d ∈ reach i := sub (mem_filter.mpr ⟨hj,.refl⟩)
    exact hn (TransGen.tail' (mem_filter.mp hp).2 e)

end Letac.Steps
