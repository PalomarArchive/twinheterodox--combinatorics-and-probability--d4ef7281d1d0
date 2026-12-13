module

public import Letac.Systems
-- Bound concurrent certificate checks on a clean build.
import Letac.Cert.N5P2K04

@[expose] public section
namespace Letac.Packed
set_option maxRecDepth 12000
set_option maxHeartbeats 30000000

private def treeN5P4K04 : Tree :=
  .leaf 24581

theorem okN5P4K04 : impossible 5 4 [2] :=
  certified _ _ _ treeN5P4K04 (by decide +kernel)


end Letac.Packed
