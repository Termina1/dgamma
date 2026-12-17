module DGamma.CP5L3R8RetirementFromOwnSuffix

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5RetirementHistorySpike
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Locate the provenance-forced retirement in the exact classified birth's
||| own suffix, keeping its strict position on the original timeline.
export
0 l3r8RetirementFromOwnSuffix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  (tape : Transitions initial finalState) ->
  (premises : CanonicalizationPremises name key world error value protocol nameEq keyEq tape) ->
  {stamp : RegistrationGeneration name} ->
  (closed : DeletedGenerationClassification name key world error value nameEq tape stamp) ->
  (retirement : LocatedActionOccurrence (ORetire (generationName stamp)) tape **
    LT (generationBirthOrdinal stamp) (locatedActionOrdinal retirement))
l3r8RetirementFromOwnSuffix {name} {key} {world} {error} {value}
  nameEq keyEq protocol tape premises {stamp} closed =
  position (deletedOccurrence closed) (deletedOccurrenceGeneration closed)
    (retirementOccurrenceLocated name key world error value (afterRegistration (deletedOccurrence closed))
      (ORetire (generationName stamp)) (childRetirementAtGeneratedOccurrence protocol nameEq keyEq tape
        (generationName stamp) (deletedParent closed) (deletedComponent closed) (deletedOccurrence closed)
        (replayAligned (chainReplayCapital premises)) (replayDiscipline (chainReplayCapital premises))
        (deletedParentEpisodeCloses closed)))
  where
    0 prefixStrict : {start, before, afterState, cut : SystemState name key value world error} ->
      (prior : Transitions start before) -> (birth : Transition before afterState) -> (middle : Transitions afterState cut) ->
      LT (transitionCount prior) (transitionCount (appendTransitions prior (MoreTransitions birth middle)))
    prefixStrict NoTransitions _ _ = LTESucc LTEZero
    prefixStrict (MoreTransitions _ rest) birth middle = LTESucc (prefixStrict rest birth middle)

    0 position : (born : LocatedGeneratedRegistration (generationName stamp) (deletedParent closed) (deletedComponent closed) tape) ->
      registrationGeneration born = stamp ->
      LocatedActionOccurrence (ORetire (generationName stamp)) (afterRegistration born) ->
      (retirement : LocatedActionOccurrence (ORetire (generationName stamp)) tape **
        LT (generationBirthOrdinal stamp) (locatedActionOrdinal retirement))
    position (MkLocatedGeneratedRegistration _ _ prior birth _ _ split) exact
      (MkLocatedActionOccurrence beforeRetire afterRetire middle retire later actionExact localSplit) =
      (MkLocatedActionOccurrence beforeRetire afterRetire (appendTransitions prior (MoreTransitions birth middle)) retire later actionExact
        (trans (appendTransitionsAssociative prior (MoreTransitions birth middle) (MoreTransitions retire later))
          (trans (cong (\segment => appendTransitions prior (MoreTransitions birth segment)) localSplit) split)) **
        replace {p = \earlier => LT earlier (transitionCount (appendTransitions prior (MoreTransitions birth middle)))}
          (cong generationBirthOrdinal exact) (prefixStrict prior birth middle))
