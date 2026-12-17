module DGamma.CP5NativeEndpointFrame

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R1ClassifiedBirth

import DGamma.CP5O20ChainCurrentDisappearanceSpike
import DGamma.CP5O20DeletionDisappearanceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Endpoint part of Lemma 72 (lines 2262–2299): keep exact effects and
||| outside controls, identify every recorded withdrawal, and exclude all
||| classified closing births. This is built by the deletion producer alone;
||| an already sorted schedule can also supply it for compatibility.
public export
record NativeEndpointFrame
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error}
  {nameEq : DecEq name} {keyEq : DecEq key}
  {initial, finalState : SystemState name key value world error}
  (original : Transitions initial finalState) where
  constructor MkNativeEndpointFrame
  frameFinal : SystemState name key value world error
  0 frameReplay : ReplayInvariantBundle name key world error value protocol nameEq keyEq original
  frameEndpoint : CanonicalEndpointRelation name key world error value nameEq keyEq finalState frameFinal
  0 frameWithdrawnClassified : (stamp : RegistrationGeneration name) ->
    Elem stamp (endpointWithdrawnGenerations frameEndpoint) ->
    DeletedGenerationClassification name key world error value nameEq original stamp
  0 frameClassifiedAbsent : (stamp : RegistrationGeneration name) ->
    DeletedGenerationClassification name key world error value nameEq original stamp ->
    lookupFiber {name} {key} {value} {world} {error} @{nameEq} (generationName stamp)
      (registry frameFinal) = Nothing

||| Withdrawals at the reached reduced endpoint come from the actual typed
||| deletion history, not from either registration correspondence's claims.
public export
0 frameClassifyInHistory :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {initial, finalState : SystemState name key value world error} ->
  {original : Transitions initial finalState} ->
  (history : List (entry : RegistrationGeneration name **
    DeletedGenerationClassification name key world error value nameEq original entry)) ->
  (stamp : RegistrationGeneration name) ->
  Elem stamp (map DGamma.CP5ConfluenceDeletionChainSpike.classifiedGeneration history) ->
  DeletedGenerationClassification name key world error value nameEq original stamp
frameClassifyInHistory ((stamp ** found) :: _) stamp Here = found
frameClassifyInHistory (_ :: later) stamp (There member) = frameClassifyInHistory later stamp member

||| No ordering, placement, or occurrence replay is required to read the
||| exact endpoint of the already constructive closing-deletion chain.
public export
0 nativeReductionFrame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  (original : Transitions initial finalState) ->
  (premises : CanonicalizationPremises name key world error value protocol nameEq keyEq original) ->
  (reduction : ClosingFreeReduction name key world error value protocol nameEq keyEq original) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq original ->
  NativeEndpointFrame {protocol} {nameEq} {keyEq} original
nativeReductionFrame {name} {key} {world} {error} {value} nameEq keyEq protocol original premises reduction unique =
  MkNativeEndpointFrame (reducedFinal reduction) (chainReplayCapital premises) (cumulativeEndpoint reduction)
    (\stamp, member => frameClassifyInHistory (deletionGenerationHistory reduction) stamp
      (replace {p = Elem stamp} (sym (deletionHistoryAligned reduction)) member))
    (o20ClassifiedChainAbsent name key world error value protocol nameEq keyEq (the (DecEq (RegistrationGeneration name)) %search)
      original (reducedTrace reduction) premises (reductionDeletionDerivation reduction)
      (reducedClosingFree reduction) unique)

||| Compatibility with the guard-preserving canonical presentation: no
||| classified name can reappear when sorting a closing-free trace.
public export
0 nativeSortedFrame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalState : SystemState name key value world error} ->
  {original : Transitions initial finalState} ->
  (capital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq original) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq original ->
  NativeEndpointFrame {protocol} {nameEq} {keyEq} original
nativeSortedFrame {nameEq} {keyEq} {original} capital unique =
  MkNativeEndpointFrame (canonicalFinal (canonicalSchedule capital)) (chainReplayCapital (capitalPremises capital))
    (canonicalEndpoint (canonicalSchedule capital)) (canonicalWithdrawnClassified capital)
    (\stamp, classified => o20ReducedAbsenceSurvivesSorting nameEq keyEq original capital (generationName stamp)
      (frameClassifiedAbsent (nativeReductionFrame nameEq keyEq protocol original (capitalPremises capital)
        (capitalReduction capital) unique) stamp classified))

||| When a current birth is withdrawn, raw uniqueness identifies the stamp
||| justified by the endpoint relation with the authentic current stamp.
export
0 nativeFrameWithdrawalClassifies :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalState : SystemState name key value world error} ->
  {original : Transitions initial finalState} ->
  (frame : NativeEndpointFrame {protocol} {nameEq} {keyEq} original) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq original ->
  (actor : name) -> Elem actor (endpointWithdrawnNames (frameEndpoint frame)) ->
  (stamp : RegistrationGeneration name) -> CurrentGenerationBirth name key world error value original actor stamp ->
  DeletedGenerationClassification name key world error value nameEq original stamp
nativeFrameWithdrawalClassifies {name} {key} {world} {error} {value} {nameEq} {original} frame unique actor omitted stamp current =
  case endpointNameHasWithdrawnGeneration (frameEndpoint frame) actor omitted of
    (ordinal ** member) => atStamp ordinal (frameWithdrawnClassified frame (MkRegistrationGeneration actor ordinal) member)
  where
    0 atStamp : (ordinal : Nat) -> DeletedGenerationClassification name key world error value nameEq original
      (MkRegistrationGeneration actor ordinal) -> DeletedGenerationClassification name key world error value nameEq original stamp
    atStamp ordinal classified = case l3r1ClassifiedInsertOccurrence classified of
      (birth ** exact) => replace {p = DeletedGenerationClassification name key world error value nameEq original}
        (sym (trans (currentBirthStampExact current) (trans (cong (MkRegistrationGeneration actor)
          (uniqueInsertionPosition unique actor (currentBirthParent current) (ChildOf (deletedParent classified))
            (currentBirthComponent current) (deletedComponent classified) (currentLocatedBirth current) birth)) exact))) classified

||| Use a separately proved same-name effect/control bridge to read a frame
||| at another endpoint. Both the exact withdrawal list and the underlying
||| history remain the ones certified by the original frame.
public export
0 nativeRetargetFrame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalState : SystemState name key value world error} ->
  {original : Transitions initial finalState} ->
  (source : NativeEndpointFrame {protocol} {nameEq} {keyEq} original) ->
  (target : SystemState name key value world error) ->
  SystemEquivalent name key world error value nameEq keyEq (frameFinal source) target ->
  NativeEndpointFrame {protocol} {nameEq} {keyEq} original
nativeRetargetFrame {name} {key} {world} {error} {value} {nameEq} {keyEq} {finalState} source target bridge =
  MkNativeEndpointFrame target (frameReplay source)
    (MkCanonicalEndpointRelation (endpointWithdrawnNames (frameEndpoint source))
      (endpointWithdrawnGenerations (frameEndpoint source))
      (MkEffectStateRelated
        (trans (ambientExact (endpointEffectsEquivalent (frameEndpoint source))) (ambientExact (effectsEquivalent bridge)))
        (\actor => trans (tablesExact (endpointEffectsEquivalent (frameEndpoint source)) actor)
          (tablesExact (effectsEquivalent bridge) actor)))
      (\actor, outside => fiberControlMaybeTransitive
        (endpointControlsOutside (frameEndpoint source) actor outside) (controlPointwise (controlsEquivalent bridge) actor))
      (\actor, member => keepWithdrawal actor (endpointNamesWithdrawn (frameEndpoint source) actor member))
      (endpointNameHasWithdrawnGeneration (frameEndpoint source)))
    (frameWithdrawnClassified source)
    (\stamp, classified => keepAbsence (generationName stamp) (frameClassifiedAbsent source stamp classified))
  where
    0 absence : {a, b : Maybe (Fiber name key value world error)} ->
      a = Nothing -> FiberControlMaybeRelated a b -> b = Nothing
    absence Refl NoControlFibers = Refl

    0 keepAbsence : (actor : name) ->
      lookupFiber {name} {key} {world} {error} {value} @{nameEq} actor (registry (frameFinal source)) = Nothing ->
      lookupFiber {name} {key} {world} {error} {value} @{nameEq} actor (registry target) = Nothing
    keepAbsence actor absent = absence absent (controlPointwise (controlsEquivalent bridge) actor)

    0 keepWithdrawal : (actor : name) -> WithdrawnNameResult nameEq actor finalState (frameFinal source) ->
      WithdrawnNameResult nameEq actor finalState target
    keepWithdrawal actor (NameAlreadyAbsent originalAbsent reachedAbsent) =
      NameAlreadyAbsent originalAbsent (keepAbsence actor reachedAbsent)
    keepWithdrawal actor (VestigialNameWithdrawn fiber found retiredFlag inactive empty reachedAbsent) =
      VestigialNameWithdrawn fiber found retiredFlag inactive empty (keepAbsence actor reachedAbsent)
