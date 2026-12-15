module DGamma.CP5L3R27NoFinitePeer

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionBoundaryPlan
import DGamma.CP5L3R18ClosingRow
import DGamma.CP5L3R27FiniteRowExclusion
import DGamma.CP5L3R27ObservedClosingAt
import DGamma.CP5L3R27UseFiniteRowExclusion
import Data.List.Elem
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

||| Coverage comes from the positive current-generation lookup into the
||| actual finite environment, never from a caller-selected list of names.
public export
0 l3r27NoFinitePeer :
  {name, key, world, error, observed : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {live : GenerationEnvironment name} ->
  {deleted : List (RegistrationGeneration name)} -> {finalState : SystemState name key value world error} ->
  {observe : Component key value world error -> observed} -> {wanted : observed} ->
  All (\entry => L3R27FiniteRowExclusion nameEq live deleted finalState entry observe wanted) live ->
  (actor : name) -> Not (L3R27ObservedClosingAt nameEq live deleted finalState actor observe wanted)
l3r27NoFinitePeer {nameEq} {live} {deleted} {finalState} {observe} {wanted} excluded actor (row ** exact) =
  l3r27UseFiniteRowExclusion {nameEq} {live} {deleted} {finalState} {observe} {wanted}
    {actor} {stamp = MkRegistrationGeneration actor (ordinal row)}
    (indexAll {p = \entry => L3R27FiniteRowExclusion nameEq live deleted finalState entry observe wanted}
      (currentGenerationEntryFromLookup nameEq actor (MkRegistrationGeneration actor (ordinal row)) live (currentStamp row)) excluded)
    (row ** exact)
