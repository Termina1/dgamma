module DGamma.CP5L3R24OlderStampCannotCrossRemove

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionGenerationUnique
import DGamma.CP4DeletionInactiveInvariant
import DGamma.CP4DeletionWithdrawalCurrent
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Unique scan keys make the own Remove lookup empty immediately afterward.
||| A later insertion would be stamped at the later site, not at an ordinal
||| below the post-removal site. No claim is made about final raw-name absence.
public export
0 l3r24OlderStampCannotCrossRemove :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {first, middle, finalState : SystemState name key value world error} ->
  {site, last : Nat} -> {live, finalLive : GenerationEnvironment name} ->
  {edge : Transition first middle} -> {rest : Transitions middle finalState} ->
  (child : name) -> (stamp : RegistrationGeneration name) ->
  GenerationEnvironmentNamesUnique live -> LT (generationBirthOrdinal stamp) (S site) ->
  transitionAction edge = ORemove child ->
  GenerationTraceScan nameEq site live (MoreTransitions edge rest) last finalLive ->
  Not (lookupCurrentGeneration @{nameEq} child finalLive = Just stamp)
l3r24OlderStampCannotCrossRemove {name} {key} {world} {error} {value} {nameEq} {site} {last} {live} {finalLive}
  child stamp unique earlier removes (GenerationTraceScanStep _ rest tail) finalFound =
    nothingIsNotJust (trans (sym (lookupDeleteCurrentSelf nameEq child live unique))
      (currentGenerationAtScanStart nameEq child stamp (S site) (deleteCurrentGeneration @{nameEq} child live)
        (advanceGenerationEnvironmentPreservesUnique nameEq site
          (the (Action name key value world error) (ORemove child)) live unique)
        earlier rest last finalLive
        (replace {p = \op => GenerationTraceScan nameEq (S site)
          (advanceGenerationEnvironment @{nameEq} site op live) rest last finalLive} removes tail) finalFound))
