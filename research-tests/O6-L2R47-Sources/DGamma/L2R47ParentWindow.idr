module DGamma.L2R47ParentWindow

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import Data.Bool
import Data.Nat
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R35LeafSuffix
import DGamma.L2R33NativeCoverage
import DGamma.L2R39ReleaseCoverage
import DGamma.L2R39ParentStem
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R44CanonicalRun
import DGamma.L2R45Source
import DGamma.L2R45Call
import DGamma.L2R45Survivor
import DGamma.L2R45Roots
import DGamma.L2R33LeafBlocks
import DGamma.L2R27Program
import DGamma.L2R30LeafFrames
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R30SourceReleaseTail
import DGamma.L2R34Schedule
import DGamma.L2R39CellReadback
import DGamma.L2R39RosterActivity
import DGamma.L2R39LeafBlock
import DGamma.L2R39ExtendedWindow
import DGamma.L2R47Route

%default total
%unbound_implicits off

||| The source-derived full Parent0 cell at the actual R44 destination
||| establishes activity before the independent Child3 life starts.
export
0 parentActiveOnReturn : supportedActiveAt @{fst fixtureDictionaries} 0 (canonicalDestination siblingReadySource siblingReturned) = True
parentActiveOnReturn = fst (activeInstalledAtFromCell (fst fixtureDictionaries) 0
  (canonicalDestination siblingReadySource siblingReturned) (siblingFrame 3) parentZeroAtReturn Refl)
