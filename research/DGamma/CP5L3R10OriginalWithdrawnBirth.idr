module DGamma.CP5L3R10OriginalWithdrawnBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R9CrossedReplayWord
import DGamma.CP5L3R9CrossedProjectedReplay
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5L3R10CheckedWordSite
import DGamma.CP5L3R10WordSite
import DGamma.CP5L3R10WordSiteLaws
import DGamma.CP5L3R10ConsumeSiteLaw
import DGamma.CP5L3R10LocateCheckedWordSite
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.Core
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Conversely each proposed withdrawn stamp has an actual original birth,
||| with its native dependent location and its exact parent/component.
public export
0 l3r10OriginalWithdrawnBirth : (side : Bool) -> (stamp : RegistrationGeneration Nat) ->
  Elem stamp [MkRegistrationGeneration 3 8, MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4] ->
  (parent : Nat ** component : Component Void (const Unit) Unit Void **
    occurrence : LocatedGeneratedRegistration (generationName stamp) parent component
      (DPair.fst (DPair.snd (l3r7FixtureReach side))) ** registrationGeneration occurrence = stamp)
l3r10OriginalWithdrawnBirth side stamp member = firstArm member
  where
    0 native : (child, parent, site : Nat) -> (component : Component Void (const Unit) Unit Void) ->
      L3R10WordSite site (l3r7FixtureWord side) (OInsert child (ChildOf parent) component) ->
      (p : Nat ** c : Component Void (const Unit) Unit Void **
        occurrence : LocatedGeneratedRegistration child p c (DPair.fst (DPair.snd (l3r7FixtureReach side))) **
        registrationGeneration occurrence = MkRegistrationGeneration child site)
    native child parent site component atSite =
      case l3r10LocateCheckedWordSite (DPair.snd (DPair.snd (l3r7FixtureReach side))) atSite of
        (MkLocatedActionOccurrence before afterState earlier event later actionExact split ** ordinal) =>
          (parent ** component ** MkLocatedGeneratedRegistration before afterState earlier event later actionExact split **
            cong (MkRegistrationGeneration child) ordinal)

    0 result : RegistrationGeneration Nat -> Type
    result generation = (parent : Nat ** component : Component Void (const Unit) Unit Void **
      occurrence : LocatedGeneratedRegistration (generationName generation) parent component
        (DPair.fst (DPair.snd (l3r7FixtureReach side))) ** registrationGeneration occurrence = generation)

    0 notEmpty : {stamp : RegistrationGeneration Nat} -> Elem stamp [] -> Void
    notEmpty Here impossible
    notEmpty (There _) impossible

    0 lastArm : {generation : RegistrationGeneration Nat} -> Elem generation [MkRegistrationGeneration 2 4] -> result generation
    lastArm Here = native 2 0 4 (l3r7FixtureComponent 2)
      (L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordHead)
    lastArm (There absent) = void (notEmpty absent)

    0 secondArm : {generation : RegistrationGeneration Nat} ->
      Elem generation [MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4] -> result generation
    secondArm Here = native 1 0 2 (l3r7FixtureComponent 1) (L3R10WordTail (L3R10WordTail L3R10WordHead))
    secondArm (There later) = lastArm later

    0 firstArm : {generation : RegistrationGeneration Nat} ->
      Elem generation [MkRegistrationGeneration 3 8, MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4] -> result generation
    firstArm Here = native 3 1 8 (l3r7FixtureComponent 3)
      (L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordHead)
    firstArm (There later) = secondArm later
