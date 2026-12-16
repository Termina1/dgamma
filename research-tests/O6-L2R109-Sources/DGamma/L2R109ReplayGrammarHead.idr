module DGamma.L2R109ReplayGrammarHead

import Data.DPair
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.Metatheory
import DGamma.L2R95TransferRegistryAcceptance
import DGamma.L2R100ReplaySuffixRetire
import DGamma.L2R100ReplaySuffixRoot
import DGamma.L2R109SuffixRequest

%default total
%unbound_implicits off

||| Dispatch one positively classified original request, retaining the
||| actual reached result and transporting acceptance to the next decisions.
export
replayGrammarHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, b : SystemState name key value world error} ->
  {0 action : Action name key value world error} -> {0 tag : RuleTag} ->
  (ne : DecEq name) -> (ke : DecEq key) -> SuffixRequest action tag ->
  (0 original : checkedApplyAction @{ne} @{ke} action a = Just (tag, b)) ->
  (current : SystemState name key value world error) ->
  (0 same : runtimeSnapshot a = runtimeSnapshot current) ->
  (0 valid : registryWellFormed @{ne} @{ke} current = True) ->
  Subset (SystemState name key value world error) (\next =>
    (checkedApplyAction @{ne} @{ke} action current = Just (tag, next),
     runtimeSnapshot b = runtimeSnapshot next,
     (otherName : DecEq name) -> (otherKey : DecEq key) -> registryWellFormed @{otherName} @{otherKey} next = True))
replayGrammarHead {a} {b} ne ke (SuffixRoot actor component) original current same valid =
  case replaySuffixRoot ne ke actor component a b current original same valid of
    Element next auth => Element next (fst auth, snd auth,
      \otherName, otherKey => transferRegistryAcceptance ne otherName ke otherKey next
        (checkedActionTargetValid ne ke (OInsert actor Root component) current next OInsertTag (fst auth)))
replayGrammarHead {a} {b} ne ke (SuffixRetire actor) original current same valid =
  case replaySuffixRetire ne ke actor a b current original same valid of
    Element next auth => Element next (fst auth, snd auth,
      \otherName, otherKey => transferRegistryAcceptance ne otherName ke otherKey next
        (checkedActionTargetValid ne ke (ORetire actor) current next ORetireTag (fst auth)))
