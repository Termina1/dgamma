module DGamma.CP5L3R23ConsumeLiveOrigin

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R23BirthDisposition
import DGamma.CP5L3R23ClassifyLiveOrigin
import DGamma.CP5L3R23DispositionForOrigin
import DGamma.CP5L3R23LiveResolution
import DGamma.CP5O20GlobalActivationHistorySpike
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Defer the peer query until the native scan classifies the exact current
||| birth as retained. Neither a root nor a discarded birth calls it.
public export
0 l3r23ConsumeLiveOrigin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {finalIndex : RegistrationIndexState name} ->
  {initial, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} ->
  {events : List (RegistrationEvent name key world error value)} ->
  {peerResult : RegistrationEvent name key world error value -> Type} ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex whole finalIndex events ->
  ((event : RegistrationEvent name key world error value) -> Elem event events -> peerResult event) ->
  (child : name) -> (stamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} child (indexedLiveGenerations finalIndex) = Just stamp ->
  L3R23LiveResolution nameEq whole events peerResult child stamp
l3r23ConsumeLiveOrigin scan resolve child stamp found = case l3r23ClassifyLiveOrigin scan child stamp found of
  (MkCurrentGenerationBirth Root component located stamped ** _) =>
    L3R23LiveRoot (MkCurrentGenerationBirth Root component located stamped) Refl
  (MkCurrentGenerationBirth (ChildOf parent) component located stamped ** L3R23DiscardedAtBirth closing) =>
    L3R23LiveClosing (MkCurrentGenerationBirth (ChildOf parent) component located stamped) Refl closing
  (MkCurrentGenerationBirth (ChildOf parent) component located stamped **
    L3R23RetainedAtBirth event member cut sameChild sameParent sameComponent sameStamp) =>
      L3R23LiveRetained (MkCurrentGenerationBirth (ChildOf parent) component located stamped)
        event member cut sameChild (cong ChildOf sameParent) sameComponent
        (trans sameStamp (sym (atOwnOrdinal stamped))) (resolve event member)
  where
    0 atOwnOrdinal : {site : Nat} -> stamp = MkRegistrationGeneration child site ->
      stamp = MkRegistrationGeneration child (generationBirthOrdinal stamp)
    atOwnOrdinal exact = trans exact
      (cong (MkRegistrationGeneration child) (sym (cong generationBirthOrdinal exact)))
