module DGamma.R246ReadBackControl

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R246BilateralBirthsAtCuts
import DGamma.R246ControlBirthReadback
import DGamma.R246LocatedControlSource
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce both actual row observations from the two aligned checked
||| control edges. Their linked birth readback requires only ORIGINAL
||| uniqueness; an observed row can be a child or a root.
public export
0 r246ReadBackControl :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq target ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (controlled : name) -> {action : Action name key value world error} -> O19LocalControl controlled action ->
  (reached : LocatedActionOccurrence action target) ->
  R246ControlBirthReadback name key world error value nameEq (finiteDerivationOccurrenceCorrespondence chain) controlled reached
r246ReadBackControl protocol nameEq keyEq chain sourceBundle targetBundle unique controlled control reached =
  case r246LocatedControlSource nameEq keyEq (replayAligned sourceBundle) controlled control
    (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) reached) of
    (old ** oldFound) => case r246LocatedControlSource nameEq keyEq (replayAligned targetBundle) controlled control reached of
      (new ** newFound) => case r246BilateralBirthsAtCuts protocol nameEq keyEq chain sourceBundle targetBundle unique
        (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) reached) reached controlled old new oldFound newFound of
        (oldBirth ** newBirth ** (immutable, forward, backward)) =>
          MkR246ControlBirthReadback old new oldFound newFound oldBirth newBirth immutable forward backward
