module DGamma.AllPremiseProtocol

import DGamma.AllPremiseTape
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.List.Elem
import Data.Nat
import DGamma.Metatheory

%default total
%unbound_implicits off

public export
catalog : Nat -> Maybe (Component () (const ()) () Void)
catalog Z = Just child
catalog (S _) = Nothing

||| Only components with empty programs can consume a declared dependency.
||| Providers (including dormant ones) and nonempty source programs have rank
||| zero. The generated child and the terminal-marker consumer have rank one.
public export
rank : Component () (const ()) () Void -> Maybe Nat
rank (MkComponent (MkCoeffectSpec [] _) (MkCoeffectSpec (_ :: _) _) _) = Just 0
rank (MkComponent (MkCoeffectSpec [] _) (MkCoeffectSpec [] _) []) = Just 1
rank (MkComponent (MkCoeffectSpec [] _) (MkCoeffectSpec [] _) (_ :: _)) = Just 0
rank (MkComponent (MkCoeffectSpec (_ :: _) _) (MkCoeffectSpec (_ :: _) _) _) = Nothing
rank (MkComponent (MkCoeffectSpec (_ :: _) _) (MkCoeffectSpec [] _) []) = Just 1
rank (MkComponent (MkCoeffectSpec (_ :: _) _) (MkCoeffectSpec [] _) (_ :: _)) = Nothing

0 inProgramRankZero : (c : Component () (const ()) () Void) ->
  (step : StepEffect () (const ()) () Void (dependencies (componentDependencies c)) (componentProvisions c)) ->
  Elem step (componentProgram c) -> (n : Nat) -> rank c = Just n -> n = 0
inProgramRankZero (MkComponent (MkCoeffectSpec [] _) (MkCoeffectSpec (_ :: _) _) _) _ _ _ Refl = Refl
inProgramRankZero (MkComponent (MkCoeffectSpec [] _) (MkCoeffectSpec [] _) []) _ member _ _ = absurd member
inProgramRankZero (MkComponent (MkCoeffectSpec [] _) (MkCoeffectSpec [] _) (_ :: _)) _ _ _ Refl = Refl
inProgramRankZero (MkComponent (MkCoeffectSpec (_ :: _) _) (MkCoeffectSpec (_ :: _) _) _) _ _ _ Refl impossible
inProgramRankZero (MkComponent (MkCoeffectSpec (_ :: _) _) (MkCoeffectSpec [] _) []) _ member _ _ = absurd member
inProgramRankZero (MkComponent (MkCoeffectSpec (_ :: _) _) (MkCoeffectSpec [] _) (_ :: _)) _ _ _ Refl impossible

0 supplyingRankZero : (c : Component () (const ()) () Void) ->
  (k : ()) -> Elem k (dependencies (componentProvisions c)) -> (n : Nat) -> rank c = Just n -> n = 0
supplyingRankZero (MkComponent _ (MkCoeffectSpec [] _) _) _ member _ _ = absurd member
supplyingRankZero (MkComponent (MkCoeffectSpec [] _) (MkCoeffectSpec (_ :: _) _) _) _ _ _ ranked = sym (justInjective ranked)
supplyingRankZero (MkComponent (MkCoeffectSpec (_ :: _) _) (MkCoeffectSpec (_ :: _) _) _) _ _ _ Refl impossible

0 consumingRankOne : (c : Component () (const ()) () Void) ->
  (k : ()) -> Elem k (dependencies (componentDependencies c)) -> (n : Nat) -> rank c = Just n -> n = 1
consumingRankOne (MkComponent (MkCoeffectSpec [] _) _ _) _ member _ _ = absurd member
consumingRankOne (MkComponent (MkCoeffectSpec (_ :: _) _) (MkCoeffectSpec (_ :: _) _) _) _ _ _ Refl impossible
consumingRankOne (MkComponent (MkCoeffectSpec (_ :: _) _) (MkCoeffectSpec [] _) []) _ _ _ Refl = Refl
consumingRankOne (MkComponent (MkCoeffectSpec (_ :: _) _) (MkCoeffectSpec [] _) (_ :: _)) _ _ _ Refl impossible

0 yields : (p, c : Component () (const ()) () Void) ->
  (step : StepEffect () (const ()) () Void (dependencies (componentDependencies p)) (componentProvisions p)) ->
  (tag, rp, rc : Nat) -> Elem step (componentProgram p) ->
  rank p = Just rp -> rank c = Just rc -> registrationYieldTag step = Just tag -> catalog tag = Just c -> LT rp rc
yields p c step Z rp rc member rankedP rankedC _ cataloged =
  case cataloged of
    Refl => case rankedC of
      Refl => replace {p = \n => LT n 1} (sym (inProgramRankZero p step member rp rankedP)) (LTESucc LTEZero)
yields _ _ _ (S _) _ _ _ _ _ _ Refl impossible

public export
protocol : RegistrationProtocol () (const ()) () Void
protocol = MkRegistrationProtocol catalog rank yields
  (\p, c, rp, rc, rankedP, rankedC, k, supply, demand =>
    replace {p = \n => LT n rc} (sym (supplyingRankZero p k supply rp rankedP))
      (replace {p = LT 0} (sym (consumingRankOne c k demand rc rankedC)) (LTESucc LTEZero)))
