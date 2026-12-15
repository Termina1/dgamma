module DGamma.L2R65EmitterRank

import Data.List
import Data.List.Elem
import Data.Nat
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R65FreshRanks

%default total
%unbound_implicits off

||| Membership in a ranked parent's program excludes rank 2 passive
||| leaves. Both admitted executing ranks are strictly below the child.
export
0 freshEmitterBelow : (parent : Component Bool (\_ => Unit) Unit String) ->
  (step : StepEffect Bool (\_ => Unit) Unit String (dependencies (componentDependencies parent)) (componentProvisions parent)) ->
  (rank : Nat) -> (0 inProgram : Elem step (componentProgram parent)) ->
  (0 ranked : freshRank parent = Just rank) -> LT rank 2
freshEmitterBelow (MkComponent (MkCoeffectSpec [] _) _ []) _ _ inProgram _ = absurd inProgram
freshEmitterBelow (MkComponent (MkCoeffectSpec [] _) _ (_ :: _)) _ _ _ ranked =
  replace {p = \r => LT r 2} (justInjective ranked) (LTESucc LTEZero)
freshEmitterBelow (MkComponent (MkCoeffectSpec [False] _) (MkCoeffectSpec [] _) _) _ _ _ ranked =
  replace {p = \r => LT r 2} (justInjective ranked) (LTESucc (LTESucc LTEZero))
freshEmitterBelow (MkComponent (MkCoeffectSpec [False] _) (MkCoeffectSpec (_ :: _) _) _) _ _ _ ranked = absurd (nothingIsNotJust ranked)
freshEmitterBelow (MkComponent (MkCoeffectSpec (False :: _ :: _) _) _ _) _ _ _ ranked = absurd (nothingIsNotJust ranked)
freshEmitterBelow (MkComponent (MkCoeffectSpec (True :: _) _) _ _) _ _ _ ranked = absurd (nothingIsNotJust ranked)
