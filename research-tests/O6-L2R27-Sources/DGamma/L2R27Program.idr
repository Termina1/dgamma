module DGamma.L2R27Program

import Builtin
import Prelude.Types
import Prelude.Basics
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R16AnchorStates
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Exact dependency-free callback at the selected program counter. Its
||| tagged request is interpreted by the deterministic two-entry host below.
public export
registeredStep : Nat -> StepEffect Bool (\key => Unit) Unit String [] (MkCoeffectSpec [] UniqueNil)
registeredStep tag = MkStepEffect (Just tag) (\_, local => Right (local, id)) witness
  where
    0 witness : {auto keyEq : DecEq Bool} ->
      (caps : DepValues Bool (\key => Unit) []) ->
      (before, after : LocalState Bool (\key => Unit) Unit (MkCoeffectSpec [] UniqueNil)) ->
      (undo : LocalState Bool (\key => Unit) Unit (MkCoeffectSpec [] UniqueNil) ->
        LocalState Bool (\key => Unit) Unit (MkCoeffectSpec [] UniqueNil)) ->
      Right {a = String} (before, id) = Right (after, undo) ->
      normalizeLocal (MkCoeffectSpec [] UniqueNil) before = before ->
      undo (normalizeLocal (MkCoeffectSpec [] UniqueNil) after) = before
    witness caps before _ _ Refl canonical = canonical

||| A finite host program: first yield True, execute that step (LIter),
||| then yield False and execute the second step (LFinish).
public export
registeredParent : Component Bool (\key => Unit) Unit String
registeredParent = MkComponent (MkCoeffectSpec [] UniqueNil) (MkCoeffectSpec [] UniqueNil)
  [registeredStep 0, registeredStep 1]

||| Only two supported tags, each naming a distinct actual declaration.
public export
registeredCatalog : Nat -> Maybe (Component Bool (\key => Unit) Unit String)
registeredCatalog 0 = Just (anchorComponent True)
registeredCatalog 1 = Just (anchorComponent False)
registeredCatalog (S (S other)) = Nothing

||| Like the R174 rank discipline, this host admits dependency-free
||| components only. Both catalog children are empty-program leaves.
public export
registeredProtocol : RegistrationProtocol Bool (\key => Unit) Unit String
registeredProtocol = MkRegistrationProtocol registeredCatalog rank increase noDependency
  where
    rank : Component Bool (\key => Unit) Unit String -> Maybe Nat
    rank (MkComponent (MkCoeffectSpec (_ :: _) _) _ _) = Nothing
    rank (MkComponent (MkCoeffectSpec [] _) _ []) = Just 1
    rank (MkComponent (MkCoeffectSpec [] _) _ (_ :: _)) = Just 0
    0 emitterRank : (parent : Component Bool (\key => Unit) Unit String) ->
      (step : StepEffect Bool (\key => Unit) Unit String (dependencies (componentDependencies parent)) (componentProvisions parent)) ->
      (r : Nat) -> (0 inProgram : Elem step (componentProgram parent)) -> (0 ranked : rank parent = Just r) -> 0 = r
    emitterRank (MkComponent (MkCoeffectSpec (_ :: _) _) _ _) _ _ _ ranked = absurd (nothingIsNotJust ranked)
    emitterRank (MkComponent (MkCoeffectSpec [] _) _ []) _ _ inProgram _ = absurd inProgram
    emitterRank (MkComponent (MkCoeffectSpec [] _) _ (_ :: _)) _ _ _ ranked = justInjective ranked
    0 catalogRank : (tag : Nat) -> (child : Component Bool (\key => Unit) Unit String) ->
      registeredCatalog tag = Just child -> rank child = Just 1
    catalogRank 0 _ Refl = Refl
    catalogRank 1 _ Refl = Refl
    catalogRank (S (S other)) _ absent = absurd (nothingIsNotJust absent)
    0 increase : (parent, child : Component Bool (\key => Unit) Unit String) ->
      (step : StepEffect Bool (\key => Unit) Unit String (dependencies (componentDependencies parent)) (componentProvisions parent)) ->
      (tag, p, c : Nat) -> Elem step (componentProgram parent) -> rank parent = Just p -> rank child = Just c ->
      registrationYieldTag step = Just tag -> registeredCatalog tag = Just child -> LT p c
    increase parent child step tag p c inProgram ranked childRanked _ fromCatalog =
      replace {p = \r => LT p r} (justInjective (trans (sym (catalogRank tag child fromCatalog)) childRanked))
        (replace {p = \r => LT r 1} (emitterRank parent step p inProgram ranked) (LTESucc LTEZero))
    0 noDependency : (provider, consumer : Component Bool (\key => Unit) Unit String) ->
      (p, c : Nat) -> rank provider = Just p -> rank consumer = Just c -> (wanted : Bool) ->
      Elem wanted (dependencies (componentProvisions provider)) -> Elem wanted (dependencies (componentDependencies consumer)) -> LT p c
    noDependency _ (MkComponent (MkCoeffectSpec [] _) _ _) _ _ _ _ _ _ needed = absurd needed
    noDependency _ (MkComponent (MkCoeffectSpec (_ :: _) _) _ _) _ _ _ ranked _ _ _ = absurd (nothingIsNotJust ranked)
