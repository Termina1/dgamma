module DGamma.R258IdentifyBundleBirth

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19WholeRootObstructionSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import Decidable.Equality

%default total
%unbound_implicits off

||| On the one actual reached tape, uniqueness equates the two positions;
||| the single-valued native lookup at that position equates the actions
||| (including the component, for which there is no DecEq assumption).
public export
0 r258IdentifyBundleBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {originalOrdinal, reachedOrdinal : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component originalOrdinal reachedOrdinal) ->
  (other : Component key value world error) ->
  (found : LocatedActionOccurrence (OInsert root Root other) (cursorTrace (rootCursor packet))) ->
  AttachedBundleOccurrence name key world error value nameEq keyEq (cursorTrace (rootCursor packet))
    (OInsert root Root other) (locatedActionOrdinal found) ->
  AttachedBundleOccurrence name key world error value nameEq keyEq (cursorTrace (rootCursor packet))
    (OInsert root Root component) reachedOrdinal
r258IdentifyBundleBirth {name} {key} {world} {error} {value} {nameEq} {keyEq} {root} {component}
    {reachedOrdinal} packet other found member =
  replace {p = AttachedBundleOccurrence name key world error value nameEq keyEq (cursorTrace (rootCursor packet))
      (OInsert root Root component)}
    (trans samePosition (actualOrdinal (rootSite packet)))
    (replace {p = \action => AttachedBundleOccurrence name key world error value nameEq keyEq
      (cursorTrace (rootCursor packet)) action (locatedActionOrdinal found)}
      (o19SameOrdinalAction (cursorTrace (rootCursor packet)) found (actualOccurrence (rootSite packet)) samePosition) member)
  where
    0 samePosition : locatedActionOrdinal found = locatedActionOrdinal (actualOccurrence (rootSite packet))
    samePosition = uniqueInsertionPosition (cursorUnique (rootCursor packet)) root Root Root other component
      found (actualOccurrence (rootSite packet))
