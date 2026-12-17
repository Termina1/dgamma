module DGamma.CP5L3R37LengthFromExactPair

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R32BirthLengthAt
import DGamma.CP5L3R32LocatedGeneratedBirth
import DGamma.CP5L3R37ExactBirthPair
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Forget the common component to the earlier width-only witness. Each
||| physical split is unchanged; neither field is read from the endpoints.
public export
0 l3r37LengthFromExactPair :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {sourceFirst, sourceFinal, peerFirst, peerFinal : SystemState name key value world error} ->
  {tapeL : Transitions sourceFirst sourceFinal} -> {tapeR : Transitions peerFirst peerFinal} ->
  {liveR : GenerationEnvironment name} -> {child, image : name} -> {stamp : RegistrationGeneration name} ->
  L3R37ExactBirthPair nameEq tapeL tapeR liveR child image stamp ->
  L3R32BirthLengthAt name key world error value nameEq tapeL tapeR liveR child image stamp
l3r37LengthFromExactPair
    (MkL3R37ExactBirthPair common parentL parentR
      (MkLocatedGeneratedRegistration beforeL afterL priorL edgeL restL actionL exactL)
      (MkLocatedGeneratedRegistration beforeR afterR priorR edgeR restR actionR exactR)
      sourceStamp currentPeer) =
  MkL3R32BirthLengthAt
    (MkL3R32LocatedGeneratedBirth parentL common
      (MkLocatedActionOccurrence beforeL afterL priorL edgeL restL actionL exactL) sourceStamp)
    (MkRegistrationGeneration _ (transitionCount priorR)) currentPeer
    (MkL3R32LocatedGeneratedBirth parentR common
      (MkLocatedActionOccurrence beforeR afterR priorR edgeR restR actionR exactR) Refl) Refl
