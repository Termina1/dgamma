module DGamma.CP5L3R10ProjectionClosedBirths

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
import DGamma.CP5L3R10OrderedNativeSites
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.Core
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Each accounted withdrawal is an original generated birth with the actual
||| subsequent parent Unload in its own suffix. The inner parent is actor 1
||| (Unload@15); both siblings have root parent 0 (Unload@18).
export
0 l3r10ProjectionClosedBirths : (side : Bool) -> (stamp : RegistrationGeneration Nat) ->
  Elem stamp [MkRegistrationGeneration 3 8, MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4] ->
  DeletedGenerationClassification Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach side))) stamp
l3r10ProjectionClosedBirths side stamp member = firstArm member
  where
    0 native : (child, parent, birthSite, closeSite : Nat) -> (component : Component Void (const Unit) Unit Void) ->
      L3R10WordSite birthSite (l3r7FixtureWord side) (OInsert child (ChildOf parent) component) ->
      L3R10WordSite closeSite (l3r7FixtureWord side) (LUnload parent) -> LT birthSite closeSite ->
      DeletedGenerationClassification Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
        (DPair.fst (DPair.snd (l3r7FixtureReach side))) (MkRegistrationGeneration child birthSite)
    native child parent birthSite closeSite component birth close order =
      case l3r10OrderedNativeSites (DPair.snd (DPair.snd (l3r7FixtureReach side))) birth close order of
        (MkLocatedActionOccurrence before afterState earlier event later actionExact split ** (ordinal, unload)) =>
          MkDeletedGenerationClassification parent component
            (MkLocatedGeneratedRegistration before afterState earlier event later actionExact split)
            (cong (MkRegistrationGeneration child) ordinal) unload

    0 childClose : (order : Bool) -> L3R10WordSite 15 (l3r7FixtureWord order) (LUnload 1)
    childClose False =
      L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordTail $
      L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordTail $
      L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordTail $
      L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordHead
    childClose True =
      L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordTail $
      L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordTail $
      L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordTail $
      L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordHead

    0 rootClose : (order : Bool) -> L3R10WordSite 18 (l3r7FixtureWord order) (LUnload 0)
    rootClose False =
      L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordTail $
      L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordTail $
      L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordTail $
      L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordTail $
      L3R10WordTail $ L3R10WordTail $ L3R10WordHead
    rootClose True =
      L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordTail $
      L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordTail $
      L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordTail $
      L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordTail $
      L3R10WordTail $ L3R10WordTail $ L3R10WordHead

    0 result : RegistrationGeneration Nat -> Type
    result generation = DeletedGenerationClassification Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
      (DPair.fst (DPair.snd (l3r7FixtureReach side))) generation

    0 notEmpty : {stamp : RegistrationGeneration Nat} -> Elem stamp [] -> Void
    notEmpty Here impossible
    notEmpty (There _) impossible

    0 lastArm : {generation : RegistrationGeneration Nat} -> Elem generation [MkRegistrationGeneration 2 4] -> result generation
    lastArm Here = native 2 0 4 18 (l3r7FixtureComponent 2)
      (L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordHead)
      (rootClose side) (LTESucc $ LTESucc $ LTESucc $ LTESucc $ LTESucc LTEZero)
    lastArm (There absent) = void (notEmpty absent)

    0 secondArm : {generation : RegistrationGeneration Nat} ->
      Elem generation [MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4] -> result generation
    secondArm Here = native 1 0 2 18 (l3r7FixtureComponent 1)
      (L3R10WordTail (L3R10WordTail L3R10WordHead)) (rootClose side) (LTESucc $ LTESucc $ LTESucc LTEZero)
    secondArm (There later) = lastArm later

    0 firstArm : {generation : RegistrationGeneration Nat} ->
      Elem generation [MkRegistrationGeneration 3 8, MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4] -> result generation
    firstArm Here = native 3 1 8 15 (l3r7FixtureComponent 3)
      (L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordTail $
        L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordHead)
      (childClose side) (LTESucc $ LTESucc $ LTESucc $ LTESucc $ LTESucc $ LTESucc $ LTESucc $ LTESucc $ LTESucc LTEZero)
    firstArm (There later) = secondArm later
