module

public import Letac.Cert.N5P0K01
public import Letac.Cert.N5P0K03
public import Letac.Cert.N5P0K04
public import Letac.Cert.N5P0K05
public import Letac.Cert.N5P0K06
public import Letac.Cert.N5P0K07
public import Letac.Cert.N5P0K09
public import Letac.Cert.N5P0K10
public import Letac.Cert.N5P0K12
public import Letac.Cert.N5P0K16
public import Letac.Cert.N5P0K17
public import Letac.Cert.N5P0K18

@[expose] public section
namespace Letac.Packed

theorem allN5P0 : ∀ K ∈ choices 5, impossible 5 0 K := by
  change ∀ K ∈ [[0], [1], [0, 1], [2], [0, 2], [1, 2], [0, 1, 2], [3], [0, 3], [1, 3], [0, 1, 3], [2, 3], [0, 2, 3], [1, 2, 3], [0, 1, 2, 3], [4], [0, 4], [1, 4], [0, 1, 4], [2, 4], [0, 2, 4], [1, 2, 4], [0, 1, 2, 4], [3, 4], [0, 3, 4], [1, 3, 4], [0, 1, 3, 4], [2, 3, 4], [0, 2, 3, 4], [1, 2, 3, 4], [0, 1, 2, 3, 4]], impossible 5 0 K
  intro K hK
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hK
  rcases hK with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact okN5P0K01
  · exact okN5P0K02
  · exact okN5P0K03
  · exact okN5P0K04
  · exact okN5P0K05
  · exact okN5P0K06
  · exact okN5P0K07
  · exact okN5P0K08
  · exact okN5P0K09
  · exact okN5P0K10
  · exact okN5P0K11
  · exact okN5P0K12
  · exact okN5P0K13
  · exact okN5P0K14
  · exact okN5P0K15
  · exact okN5P0K16
  · exact okN5P0K17
  · exact okN5P0K18
  · exact okN5P0K19
  · exact okN5P0K20
  · exact okN5P0K21
  · exact okN5P0K22
  · exact okN5P0K23
  · exact okN5P0K24
  · exact okN5P0K25
  · exact okN5P0K26
  · exact okN5P0K27
  · exact okN5P0K28
  · exact okN5P0K29
  · exact okN5P0K30
  · exact okN5P0K31

end Letac.Packed
