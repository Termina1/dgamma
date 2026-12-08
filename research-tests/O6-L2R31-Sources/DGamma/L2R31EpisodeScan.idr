module DGamma.L2R31EpisodeScan

import Builtin
import Prelude.Basics
import Prelude.Types
import Prelude.EqOrd
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3Attached
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Anchors
import DGamma.L2R6Phase
import DGamma.L2R7Classifier
import DGamma.L2R8NativeWords
import DGamma.L2R18ReleaseInterval
import DGamma.L2R20RetireScans
import DGamma.L2R21Episode
import DGamma.L2R26WordBirth
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RootRouteEvidence
import DGamma.L2R30SourceReleaseTail
import DGamma.L2R31TerminalCatalog
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The authentic episode prefix reified at the final remove. A scan of
||| that actual declared-key overlap hits exactly its final physical slot.
public export
record EpisodeNativeStem (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (comp : Component key value world error)
  {initial, boundary : SystemState name key value world error} (pre : Transitions initial boundary) where
  constructor MkEpisodeNativeStem
  stemTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre
  stemFinalSlot : Nat
  0 stemCutExact : transitionCount pre = S stemFinalSlot
  0 stemReleaseHit : Elem stemFinalSlot (scanReleaseOrdinals ne ke comp 0 (transitionCount pre) stemTrail)
