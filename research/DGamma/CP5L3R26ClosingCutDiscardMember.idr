module DGamma.CP5L3R26ClosingCutDiscardMember

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22ReadLivePrefix
import DGamma.CP5L3R23ClosingCut
import DGamma.CP5L3R26DiscardAtCheckedSplit
import DGamma.CP5O20GlobalActivationHistorySpike
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Join the R23 cut to the original scanner by its actual prefix, checked
||| edge and suffix. The discard is the cut's stamped child, not any older
||| discard at that raw key. No premise about the final registry is used.
public export
0 l3r26ClosingCutDiscardMember :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {initial, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} -> {finalIndex : RegistrationIndexState name} ->
  {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex whole finalIndex events ->
  {child, parent : name} -> {component : Component key value world error} -> {site : Nat} ->
  L3R23ClosingCut nameEq whole child parent component site ->
  Elem (MkRegistrationGeneration child site) (indexedDeletedGenerations finalIndex)
l3r26ClosingCutDiscardMember {nameEq} {finalIndex} {events} scanned {child} {parent} {component}
  (MkL3R23ClosingCut (MkRegistrationIndexState _ _ _ _) _ _ birth rest beforeCut shape closure) =
    case l3r22ReadLivePrefix beforeCut of
      (prior ** (split, count, _)) => replace
        {p = \at => Elem (MkRegistrationGeneration child at) (indexedDeletedGenerations finalIndex)} count
        (l3r26DiscardAtCheckedSplit prior birth rest child parent component shape (deletedParentEpisodeCloses closure)
          (replace {p = \tape => O20NativeActivationScan nameEq Z emptyRegistrationIndex tape finalIndex events}
            (sym split) scanned))
