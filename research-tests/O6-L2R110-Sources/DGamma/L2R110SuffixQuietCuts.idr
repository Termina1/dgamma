module DGamma.L2R110SuffixQuietCuts

import Data.List
import Data.List.Quantifiers
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R6ForcedScan
import DGamma.L2R32PhysicalCuts
import DGamma.L2R74ReleaseGuardFalse
import DGamma.L2R74ReleaseQuietCuts
import DGamma.L2R109RequestedTape
import DGamma.L2R109SuffixRequest

%default total
%unbound_implicits off

||| Root Insert and Retire cannot trigger the native release classifier.
||| The request witness ties each use to the actual edge and its source.
export
0 suffixQuietCuts : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (seed : Component key value world error) ->
  {first, a, z : SystemState name key value world error} -> (past : Transitions first a) ->
  {0 tape : Transitions a z} -> {0 word : List (Action name key value world error, RuleTag)} ->
  (0 actual : RequestedTape tape word) -> (0 syntax : All (\req => SuffixRequest (fst req) (snd req)) word) ->
  ReleaseQuietCuts ne ke seed past tape
suffixQuietCuts ne ke seed past RequestsEnd [] = NativeCutEnd
suffixQuietCuts {name} {key} {world} {error} {value} ne ke seed {a} past
    (RequestsStep edge {op} {tag} label _ later) (role :: rest) =
  NativeCutStep (trans (cong (ownChildReleaseStep ne ke seed a) label) (silent op tag role))
    (suffixQuietCuts ne ke seed (appendTransitions past (MoreTransitions edge NoTransitions)) later rest)
  where
    0 silent : (request : Action name key value world error) -> (rule : RuleTag) ->
      (0 form : SuffixRequest request rule) -> ownChildReleaseStep ne ke seed a request = False
    silent _ _ (SuffixRoot _ _) = Refl
    silent _ _ (SuffixRetire _) = Refl
