module DGamma.L2R65DependencyRank

import Data.List
import Data.List.Elem
import Data.Nat
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R65FreshRanks

%default total
%unbound_implicits off

||| Every admitted dependency edge goes from an executing rank-0 False
||| provider to a rank-1 consumer. Passive True children cannot supply it.
export
0 freshDependencyIncreases : (provider, consumer : Component Bool (\_ => Unit) Unit String) ->
  (pr, cr : Nat) -> (0 providerRanked : freshRank provider = Just pr) ->
  (0 consumerRanked : freshRank consumer = Just cr) -> (k : Bool) ->
  (0 supplied : Elem k (dependencies (componentProvisions provider))) ->
  (0 needed : Elem k (dependencies (componentDependencies consumer))) -> LT pr cr
freshDependencyIncreases provider consumer pr cr providerRanked consumerRanked k supplied needed =
  case consumerFacts consumer cr k consumerRanked needed of
    (keyIsFalse, rankOne) => replace {p = \r => LT pr r} rankOne
      (replace {p = \r => LT r 1} (providerFact provider pr providerRanked
        (replace {p = \key => Elem key (dependencies (componentProvisions provider))} keyIsFalse supplied))
        (LTESucc LTEZero))
  where
    0 consumerFacts : (comp : Component Bool (\_ => Unit) Unit String) -> (r : Nat) -> (key : Bool) ->
      (0 ranked : freshRank comp = Just r) ->
      (0 member : Elem key (dependencies (componentDependencies comp))) -> (key = False, 1 = r)
    consumerFacts (MkComponent (MkCoeffectSpec [] _) _ _) _ _ _ member = absurd member
    consumerFacts (MkComponent (MkCoeffectSpec [False] _) (MkCoeffectSpec [] _) _) _ _ ranked Here =
      (Refl, justInjective ranked)
    consumerFacts (MkComponent (MkCoeffectSpec [False] _) (MkCoeffectSpec [] _) _) _ _ _ (There later) = absurd later
    consumerFacts (MkComponent (MkCoeffectSpec [False] _) (MkCoeffectSpec (_ :: _) _) _) _ _ ranked _ = absurd (nothingIsNotJust ranked)
    consumerFacts (MkComponent (MkCoeffectSpec (False :: _ :: _) _) _ _) _ _ ranked _ = absurd (nothingIsNotJust ranked)
    consumerFacts (MkComponent (MkCoeffectSpec (True :: _) _) _ _) _ _ ranked _ = absurd (nothingIsNotJust ranked)

    0 providerFact : (comp : Component Bool (\_ => Unit) Unit String) -> (r : Nat) ->
      (0 ranked : freshRank comp = Just r) ->
      (0 member : Elem False (dependencies (componentProvisions comp))) -> 0 = r
    providerFact (MkComponent (MkCoeffectSpec [] _) _ (_ :: _)) _ ranked _ = justInjective ranked
    providerFact (MkComponent (MkCoeffectSpec [] _) (MkCoeffectSpec [] _) []) _ _ member = absurd member
    providerFact (MkComponent (MkCoeffectSpec [] _) (MkCoeffectSpec [True] _) []) _ _ (There later) = absurd later
    providerFact (MkComponent (MkCoeffectSpec [] _) (MkCoeffectSpec [False] _) []) _ ranked _ = absurd (nothingIsNotJust ranked)
    providerFact (MkComponent (MkCoeffectSpec [] _) (MkCoeffectSpec (False :: _ :: _) _) []) _ ranked _ = absurd (nothingIsNotJust ranked)
    providerFact (MkComponent (MkCoeffectSpec [] _) (MkCoeffectSpec (True :: _ :: _) _) []) _ ranked _ = absurd (nothingIsNotJust ranked)
    providerFact (MkComponent (MkCoeffectSpec [False] _) (MkCoeffectSpec [] _) _) _ _ member = absurd member
    providerFact (MkComponent (MkCoeffectSpec [False] _) (MkCoeffectSpec (_ :: _) _) _) _ ranked _ = absurd (nothingIsNotJust ranked)
    providerFact (MkComponent (MkCoeffectSpec (False :: _ :: _) _) _ _) _ ranked _ = absurd (nothingIsNotJust ranked)
    providerFact (MkComponent (MkCoeffectSpec (True :: _) _) _ _) _ ranked _ = absurd (nothingIsNotJust ranked)
