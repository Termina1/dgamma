module DGamma.L2R26WordBirth

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R22SelectedObservations
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6Iteration
import DGamma.L2R23CandidateWord
import DGamma.L2R23ChainWord
import DGamma.L2R24Lifetime
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Read exact native labels from an already checked chain; every edge has
||| the real source, target, writer dictionaries and checked guard.
export
0 readExactChain : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  (run : Transitions first last) -> NativeLabelSpine run (chainWord run)
readExactChain {first} NoTransitions = ReadNothing first
readExactChain (MoreTransitions (Fired ne ke action tag checked) tail) =
  ReadOne action (Fired ne ke action tag checked) Refl (readExactChain tail)

||| Validate the immutable declaration at an actual independently checked
||| raw birth. Only the writer chooses its evaluator and its dictionaries.
export
0 declarationAtNativeBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  (ne : DecEq name) -> (actor : name) -> (parent : Parent name) -> (comp : Component key value world error) ->
  (edge : Transition first last) -> (0 label : transitionAction edge = OInsert actor parent comp) ->
  declarationAt ne actor last = Just (parent, comp)
declarationAtNativeBirth {first} {last} ne actor parent comp (Fired writer ke action tag checked) label = case label of
  Refl => cong declarationView (trans (lookupFiberDecEqCoherent ne writer actor (registry last))
    (oInsertResultLookup writer ke actor parent comp first last tag
      (checkedActionProjects writer ke (OInsert actor parent comp) first last tag checked)))

||| Following checked foreign edges and own Retires preserves the birth's
||| static parent and component until the actual selected release source.
export
0 declarationFromWordBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  (ne : DecEq name) -> (actor : name) -> (parent : Parent name) -> (comp : Component key value world error) ->
  (before, afterLabels : List (Action name key value world error)) ->
  {labels : List (Action name key value world error)} -> NativeLabelSpine run labels ->
  (0 exact : labels = before ++ OInsert actor parent comp :: afterLabels) ->
  (0 safe : All (\action => Either (Not (actor = actionOwner action)) (action = ORetire actor)) afterLabels) ->
  declarationAt ne actor last = Just (parent, comp)
declarationFromWordBirth ne actor parent comp [] afterLabels (ReadNothing state) exact safe = absurd exact
declarationFromWordBirth ne actor parent comp (_ :: earlier) afterLabels (ReadNothing state) exact safe = absurd exact
declarationFromWordBirth {name} {key} {world} {error} {value} ne actor parent comp [] afterLabels (ReadOne _ edge atBirth more) exact safe =
  case consInjective exact of
    (birthLabel, suffixLabels) => trans (keep more (replace {p = All (\action => Either (Not (actor = actionOwner action)) (action = ORetire actor))}
        (sym suffixLabels) safe)) (declarationAtNativeBirth ne actor parent comp edge (trans atBirth birthLabel))
  where
    0 keep : {source, end : SystemState name key value world error} -> {tailRun : Transitions source end} ->
      {labels : List (Action name key value world error)} -> NativeLabelSpine tailRun labels ->
      (0 accepted : All (\action => Either (Not (actor = actionOwner action)) (action = ORetire actor)) labels) ->
      declarationAt ne actor end = declarationAt ne actor source
    keep (ReadNothing state) [] = Refl
    keep {source} (ReadOne {mid} action step actual next) (choice :: choices) =
      trans (keep next choices) (stepLaw choice)
      where
        0 stepLaw : (0 which : Either (Not (actor = actionOwner action)) (action = ORetire actor)) ->
          declarationAt ne actor mid = declarationAt ne actor source
        stepLaw (Left foreign) = cong declarationView (foreignLookupSeenAcrossNative ne actor step
          (\eq => foreign (trans eq (cong actionOwner actual))))
        stepLaw (Right eq) = retireRetainsDeclaration ne actor step (trans actual eq)
declarationFromWordBirth ne actor parent comp (_ :: earlier) afterLabels (ReadOne _ edge label more) exact safe =
  declarationFromWordBirth ne actor parent comp earlier afterLabels more (snd (consInjective exact)) safe

||| Reify a literal checked chain, rather than evaluating labels or rebuilding
||| any dictionary-valued state. This definition is transparent to observers.
public export
0 nativeTrailOfChain : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  (run : Transitions first last) -> DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run
nativeTrailOfChain {first} NoTransitions = DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd first
nativeTrailOfChain {first} (MoreTransitions edge later) =
  DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep first edge later (nativeTrailOfChain later)
