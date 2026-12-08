module DGamma.L2R29MoveCut

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6Iteration
import DGamma.L2R23ChainWord
import DGamma.L2R24PhysicalRelease
import DGamma.L2R26WordBirth
import DGamma.L2R29PhysicalWord
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Prefix of the actual located birth, measured in its own native word.
export
0 physicalBirthPrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {run : Transitions initial final} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  {label : Action name key value world error} -> (birth : LocatedActionOccurrence label run) ->
  (cut : Nat) -> (0 atCut : locatedActionOrdinal birth = cut) ->
  chainWord (beforeActionOccurrence birth) = take cut (nativeActionWord trail)
physicalBirthPrefix {run} trail birth cut atCut = trans (physicalPrefixLabels birth)
  (trans (cong (\slot => take slot (chainWord run)) atCut) (cong (take cut) (sym (trailChainWord trail))))

||| Component observation of an OInsert label (no Component DecEq needed).
public export
birthDeclaration : {name, key, world, error : Type} -> {value : key -> Type} ->
  Action name key value world error -> Maybe (Component key value world error)
birthDeclaration (OInsert _ _ component) = Just component
birthDeclaration _ = Nothing
