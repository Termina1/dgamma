module DGamma.L2R66ReturnedBasePhases

import Data.DPair
import Data.Fin
import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R34Native
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R45Source
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource

import DGamma.CP3
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R32QuietReachedCapital
import DGamma.L2R42NormalWord

%default total
%unbound_implicits off

||| Preserve the authentic base's all-forced phase packet and ordered
||| Root4/Root5 terminal-phase coverage at its own reached anchor. It is
||| not retargeted to the extended whole tape or strengthened there.
export
0 returnedBasePhases : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (anchor : Nat ** QuietPrefixReachedPhases Nat Bool Unit String (\_ => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries)
    [(4, publishingRoot True), (5, publishingRoot False)] (canonicalWhole publishingReadySource returned) anchor)
returnedBasePhases (actor ** actual) =
  ((transitionCount (ownerRosterTape siblingParentStem) + length (rankedActors (rankedPeers (computedWord actual)) ++ [actor])) **
    normalizedPhases actual)
