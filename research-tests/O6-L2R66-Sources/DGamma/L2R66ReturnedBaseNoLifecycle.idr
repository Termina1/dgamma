module DGamma.L2R66ReturnedBaseNoLifecycle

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
import DGamma.L2R66AppendNoLifecycle
import DGamma.L2R66SiblingNonownerQuiet
import DGamma.L2R66RouteNoLifecycle

%default total
%unbound_implicits off

||| Use the literal stem equation and the stored native route. Prior
||| exclusion is on the authentic reordered base, not on an old replay.
export
0 returnedBaseNoLifecycle : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (other : Nat) -> (0 apart : Not (the Nat 0 = other)) ->
  NoLifecycleBy other (canonicalWhole publishingReadySource returned)
returnedBaseNoLifecycle (_ ** actual) other apart =
  appendNoLifecycle stemQuiet (routeNoLifecycle other (reorderedRoute (nativeReturn actual)))
  where
    0 stemQuiet : NoLifecycleBy other (ownerRosterTape siblingParentStem)
    stemQuiet = replace {p = NoLifecycleBy other} (sym parentStemAsPrefix) (siblingNonownerQuiet other apart)
