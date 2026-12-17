module DGamma.CP5L3R40QueriedDiscardAgreement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5O20GlobalActivationHistorySpike
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow the same physical tape with two unilateral scans. A mixed
||| disposition at a birth contradicts open versus closing on that very
||| parent suffix. Only membership at the queried stamp is transferred;
||| no equality of correspondence trees or event words is needed.
public export
0 l3r40QueriedDiscardAgreement :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {first, finish : SystemState name key value world error} -> {tape : Transitions first finish} ->
  {site : Nat} -> {start, endIn, endOut : RegistrationIndexState name} ->
  {eventsIn, eventsOut : List (RegistrationEvent name key world error value)} ->
  (stamp : RegistrationGeneration name) ->
  O20NativeActivationScan nameEq site start tape endIn eventsIn ->
  O20NativeActivationScan nameEq site start tape endOut eventsOut ->
  ( Elem stamp (indexedDeletedGenerations endIn) -> Elem stamp (indexedDeletedGenerations endOut),
    Elem stamp (indexedDeletedGenerations endOut) -> Elem stamp (indexedDeletedGenerations endIn) )
l3r40QueriedDiscardAgreement {name} {key} {world} {error} {value} {nameEq} stamp input output = go stamp input output
  where
    0 excludes : {initial, finalState : SystemState name key value world error} -> {actor : name} ->
      {suffix : Transitions initial finalState} ->
      NoParentUnload actor suffix -> ActionOccurs (LUnload actor) suffix -> Void
    excludes NoParentUnloadEnd occurrence impossible
    excludes (NoParentUnloadStep _ _ notUnload _) (ActionOccursHere _ _ exact) = notUnload exact
    excludes (NoParentUnloadStep _ _ _ further) (ActionOccursLater _ _ tail) = excludes further tail

    0 go : {initial, finalState : SystemState name key value world error} ->
      {remaining : Transitions initial finalState} -> {ordinal : Nat} ->
      {incoming, outgoingL, outgoingR : RegistrationIndexState name} ->
      {wordL, wordR : List (RegistrationEvent name key world error value)} ->
      (wanted : RegistrationGeneration name) ->
      O20NativeActivationScan nameEq ordinal incoming remaining outgoingL wordL ->
      O20NativeActivationScan nameEq ordinal incoming remaining outgoingR wordR ->
      ( Elem wanted (indexedDeletedGenerations outgoingL) -> Elem wanted (indexedDeletedGenerations outgoingR),
        Elem wanted (indexedDeletedGenerations outgoingR) -> Elem wanted (indexedDeletedGenerations outgoingL) )
    go wanted O20ActivationScanEnd O20ActivationScanEnd = (id, id)
    go wanted (O20ActivationScanOrdinary _ _ _ inShape _ inTail)
      (O20ActivationScanOrdinary _ _ _ outShape _ outTail) =
        case trans (sym inShape) outShape of Refl => go wanted inTail outTail
    go wanted (O20ActivationScanDeleted _ _ inShape _ inTail)
      (O20ActivationScanDeleted _ _ outShape _ outTail) =
        case trans (sym inShape) outShape of Refl => go wanted inTail outTail
    go wanted (O20ActivationScanRetained _ _ inShape _ inTail)
      (O20ActivationScanRetained _ _ outShape _ outTail) =
        case trans (sym inShape) outShape of Refl => go wanted inTail outTail
    go wanted (O20ActivationScanOrdinary _ _ _ inShape notGenerated _)
      (O20ActivationScanDeleted _ _ outShape _ _) =
        case trans (sym notGenerated) (cong isGeneratedRegistrationAction (trans (sym inShape) outShape)) of Refl impossible
    go wanted (O20ActivationScanOrdinary _ _ _ inShape notGenerated _)
      (O20ActivationScanRetained _ _ outShape _ _) =
        case trans (sym notGenerated) (cong isGeneratedRegistrationAction (trans (sym inShape) outShape)) of Refl impossible
    go wanted (O20ActivationScanDeleted _ _ inShape _ _)
      (O20ActivationScanOrdinary _ _ _ outShape notGenerated _) =
        case trans (sym notGenerated) (cong isGeneratedRegistrationAction (trans (sym outShape) inShape)) of Refl impossible
    go wanted (O20ActivationScanRetained _ _ inShape _ _)
      (O20ActivationScanOrdinary _ _ _ outShape notGenerated _) =
        case trans (sym notGenerated) (cong isGeneratedRegistrationAction (trans (sym outShape) inShape)) of Refl impossible
    go {incoming = MkRegistrationIndexState _ _ _ _} wanted
      (O20ActivationScanRetained _ _ inShape staysOpen _) (O20ActivationScanDeleted _ _ outShape closes _) =
        case trans (sym inShape) outShape of
          Refl => void (excludes (survivingParentEpisodeOpen staysOpen) (deletedParentEpisodeCloses closes))
    go {incoming = MkRegistrationIndexState _ _ _ _} wanted
      (O20ActivationScanDeleted _ _ inShape closes _) (O20ActivationScanRetained _ _ outShape staysOpen _) =
        case trans (sym inShape) outShape of
          Refl => void (excludes (survivingParentEpisodeOpen staysOpen) (deletedParentEpisodeCloses closes))
