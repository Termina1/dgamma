module DGamma.CP5L3R26DiscardAtCheckedSplit

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R26CarryDiscardMember
import DGamma.CP5O20GlobalActivationHistorySpike
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow a physical split on the accepted scanner. At the split's exact
||| edge an ordinary arm is impossible, and a retained arm contradicts the
||| later checked parent unload. Only the actual discarded arm writes Here.
public export
0 l3r26DiscardAtCheckedSplit :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {first, before, afterBirth, finalState : SystemState name key value world error} ->
  {site : Nat} -> {index, finalIndex : RegistrationIndexState name} ->
  {events : List (RegistrationEvent name key world error value)} ->
  (prior : Transitions first before) -> (birth : Transition before afterBirth) ->
  (rest : Transitions afterBirth finalState) ->
  (child, parent : name) -> (component : Component key value world error) ->
  transitionAction birth = OInsert child (ChildOf parent) component ->
  ActionOccurs (LUnload parent) rest ->
  O20NativeActivationScan nameEq site index (appendTransitions prior (MoreTransitions birth rest)) finalIndex events ->
  Elem (MkRegistrationGeneration child (site + transitionCount prior)) (indexedDeletedGenerations finalIndex)
l3r26DiscardAtCheckedSplit {name} {key} {world} {error} {value} {nameEq} {site} {finalIndex} NoTransitions birth rest child parent component shape closes scanned =
  replace {p = \at => Elem (MkRegistrationGeneration child at) (indexedDeletedGenerations finalIndex)}
    (sym (plusZeroRightNeutral site)) (atHead scanned)
  where
    0 excludes : {start, finish : SystemState name key value world error} ->
      {tape : Transitions start finish} -> {owner : name} ->
      NoParentUnload owner tape -> ActionOccurs (LUnload owner) tape -> Void
    excludes NoParentUnloadEnd occurrence impossible
    excludes (NoParentUnloadStep _ _ notUnload _) (ActionOccursHere _ _ exact) = notUnload exact
    excludes (NoParentUnloadStep _ _ _ further) (ActionOccursLater _ _ tail) = excludes further tail

    0 atHead : {headIndex : RegistrationIndexState name} ->
      {available : List (RegistrationEvent name key world error value)} ->
      O20NativeActivationScan nameEq site headIndex (MoreTransitions birth rest) finalIndex available ->
      Elem (MkRegistrationGeneration child site) (indexedDeletedGenerations finalIndex)
    atHead (O20ActivationScanOrdinary action _ _ readback ordinary _) =
      case trans (sym ordinary) (cong isGeneratedRegistrationAction (trans (sym readback) shape)) of Refl impossible
    atHead {headIndex = MkRegistrationIndexState _ _ _ _}
      (O20ActivationScanDeleted _ _ readback _ later) =
        case trans (sym readback) shape of
          Refl => l3r26CarryDiscardMember later (MkRegistrationGeneration child site) Here
    atHead {headIndex = MkRegistrationIndexState _ _ _ _}
      (O20ActivationScanRetained _ _ readback retained _) =
        case trans (sym readback) shape of
          Refl => void (excludes (survivingParentEpisodeOpen retained) closes)
l3r26DiscardAtCheckedSplit {site} {finalIndex} (MoreTransitions edge tail) birth rest child parent component shape closes
  (O20ActivationScanOrdinary _ _ _ _ _ later) =
    replace {p = \at => Elem (MkRegistrationGeneration child at) (indexedDeletedGenerations finalIndex)}
      (plusSuccRightSucc site (transitionCount tail))
      (l3r26DiscardAtCheckedSplit tail birth rest child parent component shape closes later)
l3r26DiscardAtCheckedSplit {site} {finalIndex} (MoreTransitions edge tail) birth rest child parent component shape closes
  (O20ActivationScanDeleted _ _ _ _ later) =
    replace {p = \at => Elem (MkRegistrationGeneration child at) (indexedDeletedGenerations finalIndex)}
      (plusSuccRightSucc site (transitionCount tail))
      (l3r26DiscardAtCheckedSplit tail birth rest child parent component shape closes later)
l3r26DiscardAtCheckedSplit {site} {finalIndex} (MoreTransitions edge tail) birth rest child parent component shape closes
  (O20ActivationScanRetained _ _ _ _ later) =
    replace {p = \at => Elem (MkRegistrationGeneration child at) (indexedDeletedGenerations finalIndex)}
      (plusSuccRightSucc site (transitionCount tail))
      (l3r26DiscardAtCheckedSplit tail birth rest child parent component shape closes later)
