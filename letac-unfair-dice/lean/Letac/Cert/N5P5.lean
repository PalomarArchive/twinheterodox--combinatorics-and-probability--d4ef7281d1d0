module

public import Letac.Cert.N5P5K01
public import Letac.Cert.N5P5K03
public import Letac.Cert.N5P5K04
public import Letac.Cert.N5P5K05
public import Letac.Cert.N5P5K06
public import Letac.Cert.N5P5K07
public import Letac.Cert.N5P5K08
public import Letac.Cert.N5P5K09
public import Letac.Cert.N5P5K10
public import Letac.Cert.N5P5K11
public import Letac.Cert.N5P5K12
public import Letac.Cert.N5P5K13
public import Letac.Cert.N5P5K15
public import Letac.Cert.N5P5K16
public import Letac.Cert.N5P5K17
public import Letac.Cert.N5P5K18
public import Letac.Cert.N5P5K19
public import Letac.Cert.N5P5K20
public import Letac.Cert.N5P5K22

@[expose] public section
namespace Letac.Packed

theorem allN5P5 : ∀ K ∈ choices 5, impossible 5 5 K := by
  change ∀ K ∈ [[0], [1], [0, 1], [2], [0, 2], [1, 2], [0, 1, 2], [3], [0, 3], [1, 3], [0, 1, 3], [2, 3], [0, 2, 3], [1, 2, 3], [0, 1, 2, 3], [4], [0, 4], [1, 4], [0, 1, 4], [2, 4], [0, 2, 4], [1, 2, 4], [0, 1, 2, 4], [3, 4], [0, 3, 4], [1, 3, 4], [0, 1, 3, 4], [2, 3, 4], [0, 2, 3, 4], [1, 2, 3, 4], [0, 1, 2, 3, 4]], impossible 5 5 K
  intro K hK
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hK
  rcases hK with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact okN5P5K01
  · exact okN5P5K02
  · exact okN5P5K03
  · exact okN5P5K04
  · exact okN5P5K05
  · exact okN5P5K06
  · exact okN5P5K07
  · exact okN5P5K08
  · exact okN5P5K09
  · exact okN5P5K10
  · exact okN5P5K11
  · exact okN5P5K12
  · exact okN5P5K13
  · exact okN5P5K14
  · exact okN5P5K15
  · exact okN5P5K16
  · exact okN5P5K17
  · exact okN5P5K18
  · exact okN5P5K19
  · exact okN5P5K20
  · exact okN5P5K21
  · exact okN5P5K22
  · exact okN5P5K23
  · exact okN5P5K24
  · exact okN5P5K25
  · exact okN5P5K26
  · exact okN5P5K27
  · exact okN5P5K28
  · exact okN5P5K29
  · exact okN5P5K30
  · exact okN5P5K31

end Letac.Packed
