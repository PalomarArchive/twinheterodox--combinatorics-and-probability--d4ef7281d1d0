module

public import LetacRolls.AllTables

@[expose] public section
noncomputable section
namespace Letac.Rolls
open Expr

namespace Tables
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def covered (L : List Palette) (x : Palette) :=
  L.contains x || L.contains (swapCD x)

theorem forward : allTables.all (covered catalog) = true := by decide +kernel
theorem backward : catalog.all (covered allTables) = true := by decide +kernel
theorem unique : catalog.all (fun x ↦ !catalog.contains (swapCD x)) = true := by decide +kernel

theorem match_iff (x : Palette) :
    admissible x ↔ x ∈ catalog ∨ swapCD x ∈ catalog := by
  have h := List.all_eq_true.mp forward
  have k := List.all_eq_true.mp backward
  simp only [covered,Bool.or_eq_true,List.contains_iff_mem] at h k
  rw [admissible,← identified,← identified,enumerated]
  exact ⟨fun e ↦ e.elim (h _) (fun he ↦ (h _ he).symm),
    fun e ↦ e.elim (k _) (fun he ↦ (k _ he).symm)⟩

theorem no_exchange (x : Palette) (hx : x ∈ catalog) : swapCD x ∉ catalog := by
  intro he
  have hh := List.all_eq_true.mp unique x hx
  rw [List.contains_iff_mem.mpr he] at hh
  contradiction

end Tables
end Letac.Rolls
