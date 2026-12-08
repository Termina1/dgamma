module DGamma.L2R33ParentBlock

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Native
import DGamma.L2R27Program
import DGamma.L2R28InternalSchedules
import DGamma.L2R29LinkedSiblingRun
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30LicensedBraid
import DGamma.L2R30CertifiedTerminal
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R30SourceReleaseTail
import DGamma.L2R32RosterStem
import Data.Fin
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the complete production grammar adapter for the actual owned
||| release-ending episode and its entire forced root bundle. The research
||| PlacedBundle alone would not establish this lifecycle block.
export
0 reachedParentOpening : {0 final : SystemState Nat Bool (\key => Unit) Unit String} ->
  (route : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (controlScheduleState False 1))
    [2,1] [(4, anchorComponent True), (5, anchorComponent False)] final) ->
  (0 active : supportedActiveAt @{fst fixtureDictionaries} 0 final = True) ->
  LocatedOpenEpisodeBlock Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0
    (appendTransitions prefixThroughSiblingRetirements (releaseRouteTrace route))
reachedParentOpening route active = productionTailBlock
  (attachRoutedLastLeaf (fst fixtureDictionaries) (snd fixtureDictionaries) 0 1 4 (anchorComponent True)
    () (registry (controlScheduleState False 1)) [2] licensedRosterStem licensedALeaf licensedBRoster apart True Here Here route active)
  where
    0 apart : Not (Elem (the Nat 1) [2])
    apart Here impossible
    apart (There p) = absurd p
