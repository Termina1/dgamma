module DGamma.CP5L3R64AdvancePartitionProgram

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48CheckedForeignLookup
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R62SnocForeign
import DGamma.CP5L3R62SnocOwn
import DGamma.CP5L3R64AlignedEdge
import DGamma.CP5L3R64ForwardName
import DGamma.CP5L3R64OwnForwardProgram
import DGamma.CP5L3R64ProgramRow
import DGamma.Metatheory
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Extend both views of the same stable partition at a native successful
||| head. The non-own word is literal and intact, even if the actor owns
||| another concurrent open episode.
public export
0 l3r64AdvancePartitionProgram :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {letters, selected, complement : List (L3R61Forward whole)} ->
  (label : L3R61Forward whole) -> (0 sameKey : forwardKeyEq label = keyEq) ->
  AlignedTransitions name key world error value nameEq keyEq whole ->
  L3R61Partition actor letters selected complement ->
  l3r64ProgramRow nameEq keyEq actor selected (lookupFiber @{nameEq} actor (registry (actionBeforeState (forwardOccurrence label)))) ->
  (picked : List (L3R61Forward whole) ** rest : List (L3R61Forward whole) **
    (L3R61Partition actor (letters ++ [label]) picked rest,
     l3r64ProgramRow nameEq keyEq actor picked (lookupFiber @{nameEq} actor (registry (actionAfterState (forwardOccurrence label))))))
l3r64AdvancePartitionProgram {name} {key} {world} {error} {value}
    nameEq keyEq actor {whole} {selected} {complement} label sameKey aligned partitioned prior =
  case decEq @{nameEq} (forwardActor label) actor of
    Yes same => (selected ++ [label] ** complement ** (l3r62SnocOwn partitioned label same,
      transportOwn (triple same)))
    No apart => case l3r64AlignedEdge nameEq keyEq (beforeActionOccurrence (forwardOccurrence label))
        (locatedTransition (forwardOccurrence label)) (afterActionOccurrence (forwardOccurrence label))
        (actionOccurrenceDecomposition (forwardOccurrence label)) aligned of
      (action ** tag ** checked ** edge) =>
        (selected ** complement ++ [label] ** (l3r62SnocForeign partitioned label apart,
          replace {p = l3r64ProgramRow nameEq keyEq actor {whole} selected}
            (sym (l3r48CheckedForeignLookup nameEq keyEq actor (actionBeforeState (forwardOccurrence label))
              (actionAfterState (forwardOccurrence label)) action tag checked
              (\same => apart (sym (trans same (cong actionOwner
                (trans (sym (cong transitionAction edge)) (locatedAction (forwardOccurrence label))))))))) prior))
  where
    0 triple : (forwardActor label = actor) ->
      (forwardNameEq label, forwardKeyEq label, forwardActor label) = (nameEq, keyEq, actor)
    triple same = rewrite l3r64ForwardName nameEq keyEq aligned label in rewrite sameKey in rewrite same in Refl

    0 rowFor : SystemState name key value world error -> List (L3R61Forward whole) ->
      (DecEq name, DecEq key, name) -> Type
    rowFor state word (nEq, kEq, who) = l3r64ProgramRow nEq kEq who word (lookupFiber @{nEq} who (registry state))

    0 transportOwn :
      (forwardNameEq label, forwardKeyEq label, forwardActor label) = (nameEq, keyEq, actor) ->
      l3r64ProgramRow nameEq keyEq actor (selected ++ [label])
        (lookupFiber @{nameEq} actor (registry (actionAfterState (forwardOccurrence label))))
    transportOwn same = replace {p = rowFor (actionAfterState (forwardOccurrence label)) (selected ++ [label])} same
      (l3r64OwnForwardProgram label
        (replace {p = rowFor (actionBeforeState (forwardOccurrence label)) selected} (sym same) prior))
