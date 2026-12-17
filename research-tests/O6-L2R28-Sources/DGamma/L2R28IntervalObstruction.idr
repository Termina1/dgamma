module DGamma.L2R28IntervalObstruction

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3Attached
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Iteration
import DGamma.L2R6Phase
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R19IndexedCore
import DGamma.L2R19PhaseStructure
import DGamma.L2R20Frontier
import DGamma.L2R23SelectedPhase
import DGamma.L2R26RawCandidate
import DGamma.L2R26WordBirth
import DGamma.L2R27ImmutableLifetime
import DGamma.L2R27ReleaseMaximum
import DGamma.L2R27Program
import DGamma.L2R27Native
import Data.Fin
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Strengthen the penultimate obstruction only when that *actual slot*
||| is non-lifecycle. The required earlier lifecycle occurs in the same
||| physical interval, strictly before its final releasing edge.
export
0 nonLifeAfterRootObstructsPhase : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace} ->
  {entry : RootCatalogEntry name key world error value} ->
  (phase : ForcedRootPhase name key world error value nameEq keyEq trail entry) ->
  (slot : Nat) -> (root : name) -> (component : Component key value world error) ->
  (nonLife : Action name key value world error) -> (0 silent : isLifecycleAction nonLife = False) ->
  (0 actual : anchorOf nameEq keyEq trail (catalogOrdinal entry) = Just (S (S (S slot)))) ->
  (0 born : nativeActionAt slot trace = Just (OInsert root Root component)) ->
  (0 following : nativeActionAt (S slot) trace = Just nonLife) -> Void
nonLifeAfterRootObstructsPhase {trace} phase slot root component nonLife silent actual born following =
  nativeOwnedSpanExcludesRoot (phasePrefix phase) (phaseExtended phase) (phaseSuffix phase) slot root component
    (transitive (lteAddRight {m = localLife} preSize) actualLifeAtOrBeforeRoot)
    (replace {p = LT slot} (sym (phasePhysicalEnd phase (S (S (S slot))) actual))
      (lteSuccRight (lteSuccRight reflexive)))
    (trans (cong (nativeActionAt slot) (phaseGlobalSplit phase)) born)
  where
    preSize : Nat
    preSize = transitionCount (phasePrefix phase)
    localLife : Nat
    localLife = locatedActionOrdinal (phaseLife phase)
    release : Nat
    release = locatedActionOrdinal (DGamma.L2R3Attached.AttachedRelease.releaseOccurrence (phaseRelease phase))
    0 releaseSlot : preSize + release = S (S slot)
    releaseSlot = cong pred (trans (plusSuccRightSucc preSize release)
      (justInjective (trans (sym (phaseAnchorEquation phase)) actual)))
    0 lifeBound : LTE (preSize + localLife) (S slot)
    lifeBound = case replace {p = LTE (S (preSize + localLife))} releaseSlot
      (replace {p = \n => LTE n (preSize + release)} (sym (plusSuccRightSucc preSize localLife))
        (plusLteMonotoneLeft preSize (S localLife) release (phaseLifeBeforeRelease phase))) of
          LTESucc le => le
    0 readLife : nativeActionAt (preSize + localLife) trace = Just (phaseLifeAction phase)
    readLife = nativeActionAtSplitOccurrence (phasePrefix phase) (phaseSuffix phase)
      (phaseGlobalSplit phase) (phaseLifeAction phase) (phaseLife phase)
    0 eitherAtBound : (n, k : Nat) -> (0 inBounds : LTE n (S k)) -> Either (LTE n k) (n = S k)
    eitherAtBound Z k _ = Left LTEZero
    eitherAtBound (S Z) Z _ = Right Refl
    eitherAtBound (S (S n)) Z (LTESucc out) = absurd out
    eitherAtBound (S n) (S k) (LTESucc smaller) = case eitherAtBound n k smaller of
      Left le => Left (LTESucc le)
      Right equal => Right (cong S equal)
    0 actualLifeAtOrBeforeRoot : LTE (preSize + localLife) slot
    actualLifeAtOrBeforeRoot = case eitherAtBound (preSize + localLife) slot lifeBound of
      Left le => le
      Right atFollowing => void (absurd (trans (sym silent)
        (trans (cong isLifecycleAction (justInjective (trans (sym following)
          (trans (cong (\at => nativeActionAt at trace) (sym atFollowing)) readLife))))
          (trans (phaseLifecycleEquation phase) (phaseLifecycleAccepted phase)))))

||| The concrete candidate with Root4 just before the two child-B controls.
public export
bothRawSwapsWord : List (Action Nat Bool (\key => Unit) Unit String)
bothRawSwapsWord = [registeredAction 0, registeredAction 1, registeredAction 2, registeredAction 3,
  registeredAction 4, registeredAction 5, registeredAction 6, registeredAction 7, registeredAction 10,
  registeredAction 8, registeredAction 9, registeredAction 11]

||| This is a fixed-word impossibility, not a result about all iterations.
||| Any native realization of this word has actual Root5 forcing and
||| maximum 11; the earlier lifecycle cannot be the intervening Retire2.
export
0 bothRawSwapsLackPhase : {last : SystemState Nat Bool (\key => Unit) Unit String} ->
  {run : Transitions (registeredState 0) last} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) run) ->
  (0 labels : nativeActionWord trail = bothRawSwapsWord) ->
  (Elem (MkRootCatalogEntry 11 5 (anchorComponent False)) (scanRootCatalog 0 trail),
   ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) trail 11,
   Not (ForcedRootPhase Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
     trail (MkRootCatalogEntry 11 5 (anchorComponent False))))
bothRawSwapsLackPhase trail labels = case adjacentHitForcesAndAttains (fst fixtureDictionaries) (snd fixtureDictionaries)
  trail 10 5 (anchorComponent False) member (rawBirthReleaseHit (fst fixtureDictionaries) (snd fixtureDictionaries)
    2 0 (anchorComponent False) trail release Refl) of
    (bound, force) => (member, force, \phase => nonLifeAfterRootObstructsPhase phase 8 4 (anchorComponent True)
      (ORetire 2) Refl bound
      (trans (nativeActionAtWord trail 8) (trans (cong (\word => head' (drop 8 word)) labels) Refl))
      (trans (nativeActionAtWord trail 9) (trans (cong (\word => head' (drop 9 word)) labels) Refl)))
  where
    0 apart : Not (the Nat 2 = 4)
    apart Refl impossible
    0 member : Elem (MkRootCatalogEntry 11 5 (anchorComponent False)) (scanRootCatalog 0 trail)
    member = replace {p = Elem (MkRootCatalogEntry 11 5 (anchorComponent False))}
      (sym (trans (catalogFromNativeLabels 0 trail) (cong (labelCatalog 0) labels))) (There (There Here))
    0 release : RawBirthRelease Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) 2 0 (anchorComponent False) run 4 10
    release = independentlyObservedRelease (fst fixtureDictionaries) 2 0 (anchorComponent False) trail bothRawSwapsWord labels
      [registeredAction 0, registeredAction 1, registeredAction 2, registeredAction 3]
      [registeredAction 5, registeredAction 6, registeredAction 7, registeredAction 10, registeredAction 8] 10 Refl Refl Refl
      [(), (), (), apart, ()]
