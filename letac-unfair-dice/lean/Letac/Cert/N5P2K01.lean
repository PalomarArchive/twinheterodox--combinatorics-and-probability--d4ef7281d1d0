module

public import Letac.Systems
-- Bound concurrent certificate checks on a clean build.
import Letac.Cert.N5P0K01

@[expose] public section
namespace Letac.Packed
set_option maxRecDepth 12000
set_option maxHeartbeats 30000000

private def treeN5P2K01 : Tree :=
  .leaf 24581

theorem okN5P2K01 : impossible 5 2 [0] :=
  certified _ _ _ treeN5P2K01 (by decide +kernel)

private def treeN5P2K02 : Tree :=
  .leaf 24581

theorem okN5P2K02 : impossible 5 2 [1] :=
  certified _ _ _ treeN5P2K02 (by decide +kernel)


end Letac.Packed
