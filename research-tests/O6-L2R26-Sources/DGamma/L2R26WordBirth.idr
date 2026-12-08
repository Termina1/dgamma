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
