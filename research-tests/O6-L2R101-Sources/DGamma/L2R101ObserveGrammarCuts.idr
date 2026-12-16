module DGamma.L2R101ObserveGrammarCuts

import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R6ForcedScan
import DGamma.L2R32PhysicalCuts
import DGamma.L2R100SuffixRequest
import DGamma.L2R101CheckedWord
import DGamma.L2R101ControlSourceReads
import DGamma.L2R101ObservedChildCut

%default total
%unbound_implicits off

||| Root Insert and Retire neither release a key nor issue Begin/Finish.
||| Every step still refers to its own checked edge and source prefix.
export
0 observeGrammarCuts : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  (seed, child : Component Bool (\_ => Unit) Unit String) ->
  {0 start, a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions a z} ->
  (past : Transitions start a) -> {0 reqs : List (Action Nat Bool (\_ => Unit) Unit String, RuleTag)} ->
  (0 word : CheckedWord tape reqs) -> (0 syntax : All (\req => SuffixRequest (fst req) (snd req)) reqs) ->
  NativeCutFacts (ObservedChildCut ne ke seed child) past tape
observeGrammarCuts ne ke seed child past WordEnd [] = NativeCutEnd
observeGrammarCuts ne ke seed child {a} past (WordStep {b} dn dk op tag checked rest) (kind :: later) =
  NativeCutStep (headGuard op tag kind) (observeGrammarCuts ne ke seed child
    (appendTransitions past (MoreTransitions (Fired {before = a} {afterState = b} dn dk op tag checked) NoTransitions)) rest later)
  where
    0 headGuard : (act : Action Nat Bool (\_ => Unit) Unit String) -> (rule : RuleTag) ->
      (0 form : SuffixRequest act rule) ->
      (ownChildReleaseStep ne ke seed a act = False, ControlSourceReads ne child a act)
    headGuard _ _ (SuffixRoot _ _) = (Refl, ())
    headGuard _ _ (SuffixRetire _) = (Refl, ())
