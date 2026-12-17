module DGamma.L2R35ExtendedRootLife

import Builtin
import Prelude.Basics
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
import DGamma.L2R33LocatedPrefix
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R35AppendedRootPlacement
import DGamma.L2R35NativeRootWord
import DGamma.L2R35OldLifeSites
import DGamma.L2R33AppendedLocations
import DGamma.L2R33ActivationPlacement
import Prelude.Interfaces
import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Frozen root-generation order on these exact extended native traces.
||| It is nonvacuous for the original parent and intentionally vacuous for
||| roots 4/5, which this Child3-only extension has not activated.
export
0 extendedBARootBeforeOwnLife : {cut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 final : SystemState Nat Bool (\key => Unit) Unit String} ->
  (run : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
    [2,1] [(4, anchorComponent True), (5, anchorComponent False)] cut) ->
  (life : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] cut final) ->
  {0 root : Nat} -> {0 comp : Component Bool (\key => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) (appendTransitions
    (appendTransitions siblingPrefix (releaseRouteTrace run))
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life))) ->
  {0 action : Action Nat Bool (\key => Unit) Unit String} ->
  (located : LocatedActionOccurrence action (appendTransitions
    (appendTransitions siblingPrefix (releaseRouteTrace run))
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life))) ->
  (0 active : isLifecycleAction action = True) -> (0 own : actionOwner action = root) ->
  LT (locatedActionOrdinal birth) (locatedActionOrdinal located)
extendedBARootBeforeOwnLife {cut} run life {root} {comp} birth {action} located active own =
  case classifyNativeAppend (appendTransitions siblingPrefix (releaseRouteTrace run))
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life) located of
      Left inside => beforeOld (prefixLocatedAction located inside) Refl
      Right outside => transitive (prefixLocationBound birth oldSite) outside
  where
    0 oldSite : NativePrefixLocation (appendTransitions siblingPrefix (releaseRouteTrace run))
      {tail = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life} birth
    oldSite = rootBeforeLeafTail (fst fixtureDictionaries) (snd fixtureDictionaries)
      (appendTransitions siblingPrefix (releaseRouteTrace run)) life birth
    0 old : LocatedActionOccurrence (OInsert root Root comp) (appendTransitions siblingPrefix (releaseRouteTrace run))
    old = prefixLocatedAction birth oldSite
    0 beforeOld : (lifeOcc : LocatedActionOccurrence action (appendTransitions siblingPrefix (releaseRouteTrace run))) ->
      (0 sameSlot : locatedActionOrdinal lifeOcc = locatedActionOrdinal located) ->
      LT (locatedActionOrdinal birth) (locatedActionOrdinal located)
    beforeOld lifeOcc sameSlot = case siblingBAOldLifeSites (locatedActionOrdinal lifeOcc) action
      (trans (sym (cong (wordSlot (locatedActionOrdinal lifeOcc)) (siblingBAReadsWord run))) (locatedWordSlot lifeOcc)) active of
        (ownerZero, afterOrigin) => case siblingBARootSites (locatedActionOrdinal birth) root comp
          (trans (sym (cong (wordSlot (locatedActionOrdinal birth)) (siblingBAReadsWord run))) (locatedWordSlot old)) of
            Left (atZero, _) => replace {p = \earlier => LT earlier (locatedActionOrdinal located)} (sym atZero)
              (replace {p = LT 0} sameSlot afterOrigin)
            Right (Left (_, rootFour)) => absurd (trans (sym (trans own rootFour)) ownerZero)
            Right (Right (_, rootFive)) => absurd (trans (sym (trans own rootFive)) ownerZero)
