module DGamma.L2R35NativeRootPlacement

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R23ChainWord
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R32LocatedWord
import DGamma.L2R32RouteBirths
import DGamma.L2R32ScheduledEarliest
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35NativeRootWord
import DGamma.L2R35ReachedRootCuts
import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Root0 uses the real empty origin; roots4/5 use the actual native
||| last-release/barrier certifier on this very BA route.
export
0 siblingBARootBirthFacts : {final : SystemState Nat Bool (\key => Unit) Unit String} ->
  (run : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
    [2,1] [(4, anchorComponent True), (5, anchorComponent False)] final) ->
  {root : Nat} -> {comp : Component Bool (\key => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) (appendTransitions siblingPrefix (releaseRouteTrace run))) ->
  (DGamma.CP3.EarliestAvailableRootBirth Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
     (appendTransitions siblingPrefix (releaseRouteTrace run)) root comp birth,
   lookupFiber {name = Nat} {key = Bool} {value = \key => Unit} {world = Unit} {error = String}
     @{fst fixtureDictionaries} root (registry (actionBeforeState birth)) = Nothing)
siblingBARootBirthFacts {final} run {root} {comp} birth =
  case siblingBARootSites (locatedActionOrdinal birth) root comp
    (trans (sym (cong (wordSlot (locatedActionOrdinal birth)) (siblingBAReadsWord run))) (locatedWordSlot birth)) of
    Left (atZero, _) => rootAtNativeOrigin (fst fixtureDictionaries) (snd fixtureDictionaries)
      {first = siblingState 0} {next = siblingState 1} 0 (siblingProgram [0,1,2]) OInsertTag Refl remaining birth atZero
    Right (Left (atTwelve, _)) => earliestNativeTailRoot (siblingEarliestRootTail run) birth
      (replace {p = LTE 12} (sym atTwelve) reflexive)
    Right (Right (atThirteen, _)) => earliestNativeTailRoot (siblingEarliestRootTail run) birth
      (replace {p = LTE 12} (sym atThirteen) (lteSuccRight reflexive))
  where
    0 remaining : Transitions (siblingState 1) final
    remaining = MoreTransitions (siblingEdge 1) (MoreTransitions (siblingEdge 2) (MoreTransitions (siblingEdge 3)
      (MoreTransitions (siblingEdge 4) (MoreTransitions (siblingEdge 5) (MoreTransitions (siblingEdge 6)
        (MoreTransitions (siblingEdge 7) (MoreTransitions (siblingEdge 8) (MoreTransitions (siblingEdge 9)
          (releaseRouteTrace run)))))))))
