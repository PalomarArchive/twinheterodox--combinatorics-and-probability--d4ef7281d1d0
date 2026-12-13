module

public import Letac.Cert.N4P4K01

@[expose] public section
namespace Letac.Packed

theorem allN4P4 : ∀ K ∈ choices 4, impossible 4 4 K := by
  change ∀ K ∈ [[0], [1], [0, 1], [2], [0, 2], [1, 2], [0, 1, 2], [3], [0, 3], [1, 3], [0, 1, 3], [2, 3], [0, 2, 3], [1, 2, 3], [0, 1, 2, 3]], impossible 4 4 K
  intro K hK
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hK
  rcases hK with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact okN4P4K01
  · exact okN4P4K02
  · exact okN4P4K03
  · exact okN4P4K04
  · exact okN4P4K05
  · exact okN4P4K06
  · exact okN4P4K07
  · exact okN4P4K08
  · exact okN4P4K09
  · exact okN4P4K10
  · exact okN4P4K11
  · exact okN4P4K12
  · exact okN4P4K13
  · exact okN4P4K14
  · exact okN4P4K15

end Letac.Packed
