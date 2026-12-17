module DGamma.CP5OccurrenceSwapRoute

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5OccurrenceSwapAt
import DGamma.CP5OccurrenceSwapCheck
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| A proposed route is supplied by a policy, not chosen during replay. Each
||| element names the left ordinal of an adjacent pair; native reachability of
||| an exchange is checked at its actual reached cut, not asserted here.
public export
data OccurrenceRoute : Nat -> List Nat -> Type where
  OccurrenceRouteEnd : {count : Nat} -> OccurrenceRoute count []
  OccurrenceRouteStep : {count, ordinal : Nat} -> {remaining : List Nat} ->
    (0 inBounds : LT (S ordinal) count) ->
    OccurrenceRoute count remaining -> OccurrenceRoute count (ordinal :: remaining)

||| Records the whole checked prefix, and stops only at the first returned
||| obstruction. The remaining ordinals are not attempted by a different
||| schedule or reclassified as forced blockers.
public export
data CheckedOccurrenceRoute :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, finalState : SystemState name key value world error} ->
  Transitions initial finalState -> List Nat -> Type where
  OccurrenceRouteComplete :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, finalState : SystemState name key value world error} -> {source : Transitions initial finalState} ->
    ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
    CheckedOccurrenceRoute protocol nameEq keyEq source []
  OccurrenceRouteBlocked :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, finalState : SystemState name key value world error} -> {source : Transitions initial finalState} ->
    {ordinal : Nat} -> {remaining : List Nat} ->
    (pair : AdjacentOccurrences ordinal source) ->
    OccurrenceSwapFailure nameEq keyEq (leftOccurrence pair) (rightOccurrence pair) ->
    CheckedOccurrenceRoute protocol nameEq keyEq source (ordinal :: remaining)
  OccurrenceRoutePassed :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, finalState : SystemState name key value world error} -> {source : Transitions initial finalState} ->
    {ordinal : Nat} -> {remaining : List Nat} ->
    (pair : AdjacentOccurrences ordinal source) ->
    AdjacentSwapOrientationEvidence (leftOccurrence pair) (rightOccurrence pair) ->
    (diamond : LocalRelationalDiamond name key world error value nameEq keyEq (leftOccurrence pair) (rightOccurrence pair)) ->
    (result : AdjacentSwapResult name key world error value protocol nameEq keyEq source
      (beforeOccurrences pair) (leftOccurrence pair) (rightOccurrence pair) (afterOccurrences pair) diamond) ->
    CheckedOccurrenceRoute protocol nameEq keyEq (swappedTrace result) remaining ->
    CheckedOccurrenceRoute protocol nameEq keyEq source (ordinal :: remaining)

||| Replay the requested ordinals in order, transporting the current native
||| bundle and authentic length through each earlier swap. No check at a
||| source cut is reused after its intervening steps have moved.
export
0 checkOccurrenceRoute :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  (source : Transitions initial finalState) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  {count : Nat} -> transitionCount source = count -> {ordinals : List Nat} ->
  OccurrenceRoute count ordinals -> CheckedOccurrenceRoute protocol nameEq keyEq source ordinals
checkOccurrenceRoute nameEq keyEq protocol source bundle lengthExact OccurrenceRouteEnd = OccurrenceRouteComplete bundle
checkOccurrenceRoute nameEq keyEq protocol source bundle lengthExact (OccurrenceRouteStep {ordinal} bound remaining) =
  case checkNativeOccurrenceSwapAt nameEq keyEq protocol source ordinal
    (replace {p = LT (S ordinal)} (sym lengthExact) bound) bundle of
      (pair ** Left obstruction) => OccurrenceRouteBlocked pair obstruction
      (pair ** Right (orientation, (diamond ** result))) => OccurrenceRoutePassed pair orientation diamond result
        (checkOccurrenceRoute nameEq keyEq protocol (swappedTrace result) (swappedPremises result)
          (trans (o19AdjacentResultCount source (beforeOccurrences pair) (leftOccurrence pair) (rightOccurrence pair)
            (afterOccurrences pair) diamond result) lengthExact) remaining)

||| The actually traversed prefix gives a finite native derivation and full
||| reached bundle even if the remaining requested route is blocked. This
||| does not identify a blocked prefix with the requested terminal order.
export
0 reachedOccurrenceRoutePrefix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalState : SystemState name key value world error} -> {source : Transitions initial finalState} ->
  {ordinals : List Nat} -> ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  CheckedOccurrenceRoute protocol nameEq keyEq source ordinals ->
  (reached : SystemState name key value world error ** target : Transitions initial reached **
    (ReplayInvariantBundle name key world error value protocol nameEq keyEq target,
     FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target))
reachedOccurrenceRoutePrefix {finalState} {source} bundle (OccurrenceRouteComplete reached) =
  (finalState ** source ** (reached, FiniteAdjacentSwapDone))
reachedOccurrenceRoutePrefix {finalState} {source} bundle (OccurrenceRouteBlocked pair obstruction) =
  (finalState ** source ** (bundle, FiniteAdjacentSwapDone))
reachedOccurrenceRoutePrefix {source} bundle (OccurrenceRoutePassed pair orientation diamond result remaining) =
  case reachedOccurrenceRoutePrefix (swappedPremises result) remaining of
    (reached ** target ** (reachedBundle, derivation)) =>
      (reached ** target ** (reachedBundle, FiniteAdjacentSwapStep source (beforeOccurrences pair) (leftOccurrence pair)
        (rightOccurrence pair) (afterOccurrences pair) orientation diamond result target derivation))
