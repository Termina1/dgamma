module DGamma.L2R51ActualFiniteObstruction

import Builtin
import Prelude.Basics
import Prelude.Types
import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R50SiblingContinuation
import DGamma.L2R50SiblingSchedule
import DGamma.L2R51ActualCrossing
import DGamma.L2R51RouteCrossing
import DGamma.L2R51WholeCrossingSplices
import DGamma.L2R51ActualWholeCrossing
import DGamma.L2R51PreparedTotalityBoundary
import DGamma.L2R51FiniteTerminal

%default total
%unbound_implicits off

||| A scoped obstruction: no frozen finite derivation from this original
||| R50 tape to this returned R50 tape. Done would identify distinct
||| native removal positions; any real node forces the false terminal
||| totality premise. This says nothing about alternative trace endpoints.
export
0 r44RejectsFinitePreparedReplay :
  (the ((base : SiblingRouteBasis) -> SiblingLives (originalBoundary base) -> SiblingLives (returnedBoundary base) -> Type)
    (\base, left, right => Not (FiniteAdjacentSwapDerivation Nat Bool Unit String (\key => Unit) (finiteSiblingProtocol [Just True, Just False, Nothing])
      (fst fixtureDictionaries) (snd fixtureDictionaries)
      (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (originalRelease base))) left)
      (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base))) right))))
    r44SiblingBasis r44ActualOriginalLives r44ActualReturnedLives
r44RejectsFinitePreparedReplay = refute r44SiblingBasis r44ActualOriginalLives r44ActualReturnedLives r44LocatedRemovalCrossing r44WholeCrossingSplices
  where
    0 ownerAt : {0 first, end : SystemState Nat Bool (\key => Unit) Unit String} -> Nat -> Transitions first end -> Maybe Nat
    ownerAt _ NoTransitions = Nothing
    ownerAt Z (MoreTransitions edge _) = Just (actionOwner (transitionAction edge))
    ownerAt (S n) (MoreTransitions _ rest) = ownerAt n rest
    0 afterCommon : {0 first, middle, next, end : SystemState Nat Bool (\key => Unit) Unit String} ->
      (common : Transitions first middle) -> (edge : Transition middle next) -> (future : Transitions next end) ->
      ownerAt (transitionCount common) (appendTransitions common (MoreTransitions edge future)) = Just (actionOwner (transitionAction edge))
    afterCommon NoTransitions edge future = Refl
    afterCommon (MoreTransitions _ tail) edge future = afterCommon tail edge future
    0 notSameOwner : (the (Maybe Nat) (Just 1) = Just 2) -> Void
    notSameOwner Refl impossible
    0 refute : (base : SiblingRouteBasis) ->
      (left : SiblingLives (originalBoundary base)) -> (right : SiblingLives (returnedBoundary base)) ->
      (crossing : LocatedReleaseCrossing Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 1 2
        (releaseRouteTrace (originalRelease base)) (releaseRouteTrace (returnedRelease base))) ->
      (framed : PreparedCrossingSplices crossing left right) ->
      Not (FiniteAdjacentSwapDerivation Nat Bool Unit String (\key => Unit) (finiteSiblingProtocol [Just True, Just False, Nothing])
        (fst fixtureDictionaries) (snd fixtureDictionaries)
        (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (originalRelease base))) left)
        (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base))) right))
    refute base left right crossing framed derivation = case finiteTerminalBundleOrIdentity derivation of
      Left same => notSameOwner (trans (sym observedSource) (trans (cong observed same) observedReturn))
      Right bundle => snd (siblingPreparedRejectsBundles base left right) bundle
      where
        0 observed : (end : SystemState Nat Bool (\key => Unit) Unit String ** Transitions (siblingState 0) end) -> Maybe Nat
        observed (_ ** tape) = ownerAt (transitionCount siblingPrefix) tape
        0 observedSource : observed (afterFive left ** extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (originalRelease base))) left) = Just 1
        observedSource = trans (cong (ownerAt (transitionCount siblingPrefix)) (originalWholeSplit framed))
          (trans (afterCommon siblingPrefix (firstRemove crossing) (MoreTransitions (secondRemove crossing) (originalFullTail framed)))
            (cong (Just . actionOwner) (firstRemoveAction crossing)))
        0 observedReturn : observed (afterFive right ** extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base))) right) = Just 2
        observedReturn = trans (cong (ownerAt (transitionCount siblingPrefix)) (returnedWholeSplit framed))
          (trans (afterCommon siblingPrefix (movedRight (removalDiamond crossing)) (MoreTransitions (movedLeft (removalDiamond crossing)) (returnedFullTail framed)))
            (cong (Just . actionOwner) (trans (movedRightAction (removalDiamond crossing)) (secondRemoveAction crossing))))
