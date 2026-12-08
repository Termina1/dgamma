module DGamma.L2R33RegistrationPrefix

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R23ChainWord
import DGamma.L2R32LocatedWord
import Data.List
import Data.List.Quantifiers
import Data.Maybe

%default total
%unbound_implicits off

||| Root insertion is intentionally allowed; this forbids only child births.
public export
nonChildInsert : {name, key, world, error : Type} -> {value : key -> Type} ->
  Action name key value world error -> Bool
nonChildInsert (OInsert _ (ChildOf _) _) = False
nonChildInsert _ = True

||| A located registration contributes its exact component-bearing action at
||| its physical ordinal. A suffix word satisfying the classifier has none.
export
0 noChildOccurrence : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} -> {run : Transitions first final} ->
  {child, parent : name} -> {component : Component key value world error} ->
  (0 clean : All (\action => nonChildInsert action = True) (chainWord run)) ->
  LocatedGeneratedRegistration child parent component run -> Void
noChildOccurrence {name} {key} {world} {error} {value} {child} {parent} {component} {run} clean occ =
  absurd (checkedSlot (registrationOrdinal occ) (chainWord run) clean
    (locatedWordSlot (MkLocatedActionOccurrence (registrationBefore occ) (registrationAfter occ)
      (beforeRegistration occ) (registrationTransition occ) (afterRegistration occ)
      (registrationAction occ) (registrationDecomposition occ))))
  where
    0 checkedSlot : (slot : Nat) -> (word : List (Action name key value world error)) ->
      All (\action => nonChildInsert action = True) word ->
      wordSlot slot word = Just (OInsert child (ChildOf parent) component) -> False = True
    checkedSlot slot [] [] equation = case equation of Refl impossible
    checkedSlot 0 (item :: rest) (yes :: later) equation = case equation of Refl => yes
    checkedSlot (S slot) (item :: rest) (yes :: later) equation = checkedSlot slot rest later equation
