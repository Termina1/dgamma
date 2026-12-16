module DGamma.CP5L3R51OriginalSpan

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R51MeasuredPrefix
import DGamma.CP5L3R51OffsetBoundary
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift the last-boundary geometry to the whole original. The anchor lies
||| after the checked Begin or the preceding own yield; the original prefix
||| is retained exactly (not merely its length, scan, or action projection).
public export
record L3R51OriginalSpan
  {name, key, world, error : Type} {value : key -> Type}
  {nameEq : DecEq name} {keyEq : DecEq key} {actor : name}
  {first, last : SystemState name key value world error} {tape : Transitions first last}
  (component : Component key value world error)
  (view : View name (dependencies (componentDependencies component)))
  (0 opening : LastOpeningResult name key world error value nameEq keyEq actor tape)
  {origin : SystemState name key value world error}
  (0 actualPrefix : Transitions first origin) (offset : Nat) where
  constructor MkL3R51OriginalSpan
  0 originalAnchor : SystemState name key value world error
  0 fromActualOpening : Transitions (openingStart opening) originalAnchor
  0 interveningTape : Transitions originalAnchor origin
  0 originalPrefixSplit : appendTransitions
    (appendTransitions (traceBeforeLastOpening opening) (MoreTransitions (beginTransition (lastOpeningStep opening)) fromActualOpening))
    interveningTape = actualPrefix
  0 openingOrPriorYield : L3R51OffsetBoundary nameEq keyEq actor component view fromActualOpening offset
  0 interveningWidth : Nat
  0 classifiedIntervening : L3R51MeasuredPrefix
    (\edge => Either (Not (actor = actionOwner (transitionAction edge))) (transitionAction edge = ORetire actor))
    interveningTape interveningWidth
