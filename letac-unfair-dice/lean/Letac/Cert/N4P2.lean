module

public import Letac.Cert.N4P2K01

@[expose] public section
namespace Letac.Packed

theorem allN4P2 : ∀ K ∈ choices 4, impossible 4 2 K := by
  change ∀ K ∈ [[0], [1], [0, 1], [2], [0, 2], [1, 2], [0, 1, 2], [3], [0, 3], [1, 3], [0, 1, 3], [2, 3], [0, 2, 3], [1, 2, 3], [0, 1, 2, 3]], impossible 4 2 K
  intro K hK
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hK
  rcases hK with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact okN4P2K01
  · exact okN4P2K02
  · exact okN4P2K03
  · exact okN4P2K04
  · exact okN4P2K05
  · exact okN4P2K06
  · exact okN4P2K07
  · exact okN4P2K08
  · exact okN4P2K09
  · exact okN4P2K10
  · exact okN4P2K11
  · exact okN4P2K12
  · exact okN4P2K13
  · exact okN4P2K14
  · exact okN4P2K15

end Letac.Packed
