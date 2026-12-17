module DGamma.L2R61LeafLifeDeterministic

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Decidable
import DGamma.L2R35LeafSuffix

%default total
%unbound_implicits off

||| Native determinism compares whole checked results, never callback
||| closures. Both tapes have the same roster from an equal predecessor.
export
0 leafLifeDeterministic : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {0 roster : List name} ->
  {0 first, again, leftEnd, rightEnd : SystemState name key value world error} ->
  (left : EmptyLeafLife {name} {key} {world} {error} {value} ne ke roster first leftEnd) -> (right : EmptyLeafLife {name} {key} {world} {error} {value} ne ke roster again rightEnd) ->
  (0 sameStart : first = again) -> leftEnd = rightEnd
leafLifeDeterministic ne ke LeafLifeDone LeafLifeDone sameStart = sameStart
leafLifeDeterministic {name} {key} {world} {error} {value} ne ke {first} {again}
  (LeafLifeThen {opened = openL} {finished = doneL} actor openLeft doneLeft leftRest)
  (LeafLifeThen {opened = openR} {finished = doneR} _ openRight doneRight rightRest) sameStart =
  leafLifeDeterministic ne ke leftRest rightRest (equalAfter (LAdvance actor) LFinishTag openSame doneLeft doneRight)
  where
    0 equalAfter : (act : Action name key value world error) -> (tag : RuleTag) ->
      {0 from, startAgain, outL, outR : SystemState name key value world error} ->
      (0 eq : from = startAgain) ->
      (0 evalL : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke} act from = Just (tag, outL)) ->
      (0 evalR : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke} act startAgain = Just (tag, outR)) ->
      outL = outR
    equalAfter act tag {outL} eq evalL evalR = cong snd (justInjective (trans
      (sym (replace {p = \source => checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke} act source = Just (tag, outL)} eq evalL)) evalR))

    0 openSame : openL = openR
    openSame = equalAfter (LBegin actor) LBeginTag sameStart openLeft openRight
