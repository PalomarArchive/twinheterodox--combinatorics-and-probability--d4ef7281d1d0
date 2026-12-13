module

public import Letac.Cert.N5P4K01
public import Letac.Cert.N5P4K03
public import Letac.Cert.N5P4K04
public import Letac.Cert.N5P4K05
public import Letac.Cert.N5P4K06
public import Letac.Cert.N5P4K07
public import Letac.Cert.N5P4K08
public import Letac.Cert.N5P4K09
public import Letac.Cert.N5P4K10
public import Letac.Cert.N5P4K11
public import Letac.Cert.N5P4K12
public import Letac.Cert.N5P4K13
public import Letac.Cert.N5P4K14
public import Letac.Cert.N5P4K15
public import Letac.Cert.N5P4K16
public import Letac.Cert.N5P4K17
public import Letac.Cert.N5P4K18
public import Letac.Cert.N5P4K19
public import Letac.Cert.N5P4K20
public import Letac.Cert.N5P4K21
public import Letac.Cert.N5P4K24
public import Letac.Cert.N5P4K25

@[expose] public section
namespace Letac.Packed

theorem allN5P4 : ∀ K ∈ choices 5, impossible 5 4 K := by
  change ∀ K ∈ [[0], [1], [0, 1], [2], [0, 2], [1, 2], [0, 1, 2], [3], [0, 3], [1, 3], [0, 1, 3], [2, 3], [0, 2, 3], [1, 2, 3], [0, 1, 2, 3], [4], [0, 4], [1, 4], [0, 1, 4], [2, 4], [0, 2, 4], [1, 2, 4], [0, 1, 2, 4], [3, 4], [0, 3, 4], [1, 3, 4], [0, 1, 3, 4], [2, 3, 4], [0, 2, 3, 4], [1, 2, 3, 4], [0, 1, 2, 3, 4]], impossible 5 4 K
  intro K hK
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hK
  rcases hK with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact okN5P4K01
  · exact okN5P4K02
  · exact okN5P4K03
  · exact okN5P4K04
  · exact okN5P4K05
  · exact okN5P4K06
  · exact okN5P4K07
  · exact okN5P4K08
  · exact okN5P4K09
  · exact okN5P4K10
  · exact okN5P4K11
  · exact okN5P4K12
  · exact okN5P4K13
  · exact okN5P4K14
  · exact okN5P4K15
  · exact okN5P4K16
  · exact okN5P4K17
  · exact okN5P4K18
  · exact okN5P4K19
  · exact okN5P4K20
  · exact okN5P4K21
  · exact okN5P4K22
  · exact okN5P4K23
  · exact okN5P4K24
  · exact okN5P4K25
  · exact okN5P4K26
  · exact okN5P4K27
  · exact okN5P4K28
  · exact okN5P4K29
  · exact okN5P4K30
  · exact okN5P4K31

end Letac.Packed
