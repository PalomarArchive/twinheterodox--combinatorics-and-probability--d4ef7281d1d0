module

public import Letac.Cert.N4P3K01

@[expose] public section
namespace Letac.Packed

theorem allN4P3 : ∀ K ∈ choices 4, impossible 4 3 K := by
  change ∀ K ∈ [[0], [1], [0, 1], [2], [0, 2], [1, 2], [0, 1, 2], [3], [0, 3], [1, 3], [0, 1, 3], [2, 3], [0, 2, 3], [1, 2, 3], [0, 1, 2, 3]], impossible 4 3 K
  intro K hK
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hK
  rcases hK with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact okN4P3K01
  · exact okN4P3K02
  · exact okN4P3K03
  · exact okN4P3K04
  · exact okN4P3K05
  · exact okN4P3K06
  · exact okN4P3K07
  · exact okN4P3K08
  · exact okN4P3K09
  · exact okN4P3K10
  · exact okN4P3K11
  · exact okN4P3K12
  · exact okN4P3K13
  · exact okN4P3K14
  · exact okN4P3K15

end Letac.Packed
