module DGamma.L2R104LocateActionWord

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R75NativeRequests
import DGamma.L2R104NativeActionWord
import DGamma.L2R104WordAt

%default total
%unbound_implicits off

||| Build an erased occurrence proof on the actual stored transition at
||| the given coordinate. No evaluator or availability reconstruction.
export
0 locateActionWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 start, end : SystemState name key value world error} -> (run : Transitions start end) ->
  (label : Action name key value world error) -> (slot : Nat) ->
  (0 read : wordAt slot (nativeActionWord run) = Just label) ->
  (site : LocatedActionOccurrence label run ** locatedActionOrdinal site = slot)
locateActionWord NoTransitions label slot read = case read of Refl impossible
locateActionWord {start} (MoreTransitions {middle} (Fired ne ke actual tag checked) rest) label Z read =
  (MkLocatedActionOccurrence start middle NoTransitions (Fired ne ke actual tag checked) rest (onlyJust read) Refl ** Refl)
  where
    0 onlyJust : {a : Type} -> {x, y : a} -> Just x = Just y -> x = y
    onlyJust Refl = Refl
locateActionWord (MoreTransitions (Fired ne ke actual tag checked) rest) label (S slot) read =
  case locateActionWord rest label slot read of
    (MkLocatedActionOccurrence source target front found tail action split ** exact) =>
      (MkLocatedActionOccurrence source target (MoreTransitions (Fired ne ke actual tag checked) front) found tail action
        (cong (MoreTransitions (Fired ne ke actual tag checked)) split) ** cong S exact)
