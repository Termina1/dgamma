module DGamma.L2R32LicensedWhole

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
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R30CertifiedTerminal
import DGamma.L2R32ReleasePhaseFrame
import DGamma.L2R32QuietReachedCapital
import DGamma.L2R32RosterStem
import DGamma.L2R32LicensedPlacement
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| The actual two-removal route satisfies the weaker pre-roster condition.
||| Its entire pre-last-Remove word is deliberately NOT remove-free.
export
0 licensedWholePhaseAndZero : {final : SystemState Nat Bool (\key => Unit) Unit String} ->
  (run : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (controlScheduleState False 1))
    [2,1] [(4, anchorComponent True), (5, anchorComponent False)] final) ->
  QuietPrefixReachedPhases Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    [(4, anchorComponent True), (5, anchorComponent False)] (appendTransitions prefixThroughSiblingRetirements (releaseRouteTrace run)) 10
licensedWholePhaseAndZero run = quietReachedSummary (fst fixtureDictionaries) (snd fixtureDictionaries) 0 4 (anchorComponent True)
  prefixThroughSiblingRetirements run
  (frameOnReachedRelease (fst fixtureDictionaries) (snd fixtureDictionaries) 0 1 4 (anchorComponent True) ()
    (registry (controlScheduleState False 1)) [2] licensedRosterStem licensedALeaf licensedBRoster apart True Here Here run)
  licensedBeforeRosterQuiet
  where
    0 apart : Not (Elem (the Nat 1) [2])
    apart Here impossible
    apart (There later) = absurd later
