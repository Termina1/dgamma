module DGamma.R283MovedControlSite

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5UniqueRawNameOrdinalCapital
import DGamma.R246TypedForwardReadback
import DGamma.R281ReachedOASuccess
import DGamma.R282SealedHop

import DGamma.R239PhysicalTail
import DGamma.R259PhysicalWord

%default total
%unbound_implicits off

||| Follow the supplied physical control through exactly this seal once
||| the reached left guard targets its slot. The next measured control has
||| the same action and native tag, and pulls back to that very slot; no
||| following right occurrence is required for this readback.
public export
0 r283MovedControlSite :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {leftRequest, rightRequest, controlAction : Action name key value world error} -> {tag : RuleTag} -> {p : Nat} ->
  {left : LocatedActionOccurrence leftRequest (cursorTrace prior)} ->
  {right : LocatedActionOccurrence rightRequest (cursorTrace prior)} ->
  (step : R281ReachedOASuccess prior left right rightOwner) ->
  (control : R239MeasuredSite controlAction tag p (cursorTrace prior)) ->
  (0 sameSlot : locatedActionOrdinal left = p) ->
  (moved : R239MeasuredSite controlAction tag (S p) (cursorTrace (nextCursor step)) **
    locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (DPair.fst (r282SealedHop step)))
      (actualOccurrence moved)) = p)
r283MovedControlSite {left} step control sameSlot =
  case r246TypedForwardReadback (DPair.fst (r282SealedHop step)) (actualOccurrence control) of
    (moved ** (origin, ruleExact, _)) => (MkR239MeasuredSite moved
      (trans (uniqueAdjacentOrdinalInjective (locatedActionOrdinal left) (locatedActionOrdinal moved) _ _ _
        ((Builtin.snd (Builtin.snd (DPair.snd (r282SealedHop step)))) moved) AdjacentMovedLeftOrdinal
          (trans origin (trans (actualOrdinal control) (sym sameSlot)))) (cong S sameSlot))
      (trans ruleExact (actualRule control)) ** trans origin (actualOrdinal control))
