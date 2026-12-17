module DGamma.L2R34Protocol

import Builtin
import Prelude.Types
import Prelude.Basics
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Entries are empty-program leaves; Nothing is a keyless leaf, not a
||| missing entry. This protocol ranks declarations, not simultaneous key
||| availability: the checked insertion still rejects conflicting providers.
public export
finiteSiblingProtocol : List (Maybe Bool) -> RegistrationProtocol Bool (\key => Unit) Unit String
finiteSiblingProtocol entries = MkRegistrationProtocol (catalog entries) rank increase noDependency
  where
    leaf : Maybe Bool -> Component Bool (\key => Unit) Unit String
    leaf Nothing = MkComponent (MkCoeffectSpec [] UniqueNil) (MkCoeffectSpec [] UniqueNil) []
    leaf (Just key) = anchorComponent key
    catalog : List (Maybe Bool) -> Nat -> Maybe (Component Bool (\key => Unit) Unit String)
    catalog [] _ = Nothing
    catalog (entry :: rest) Z = Just (leaf entry)
    catalog (_ :: rest) (S tag) = catalog rest tag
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
    0 catalogRank : (xs : List (Maybe Bool)) -> (tag : Nat) -> (child : Component Bool (\key => Unit) Unit String) ->
      catalog xs tag = Just child -> rank child = Just 1
    catalogRank [] _ _ absent = absurd (nothingIsNotJust absent)
    catalogRank (Nothing :: rest) Z _ Refl = Refl
    catalogRank (Just key :: rest) Z _ Refl = Refl
    catalogRank (_ :: rest) (S tag) child fromCatalog = catalogRank rest tag child fromCatalog
    0 increase : (parent, child : Component Bool (\key => Unit) Unit String) ->
      (step : StepEffect Bool (\key => Unit) Unit String (dependencies (componentDependencies parent)) (componentProvisions parent)) ->
      (tag, p, c : Nat) -> Elem step (componentProgram parent) -> rank parent = Just p -> rank child = Just c ->
      registrationYieldTag step = Just tag -> catalog entries tag = Just child -> LT p c
    increase parent child step tag p c inProgram ranked childRanked _ fromCatalog =
      replace {p = \r => LT p r} (justInjective (trans (sym (catalogRank entries tag child fromCatalog)) childRanked))
        (replace {p = \r => LT r 1} (emitterRank parent step p inProgram ranked) (LTESucc LTEZero))
    0 noDependency : (provider, consumer : Component Bool (\key => Unit) Unit String) ->
      (p, c : Nat) -> rank provider = Just p -> rank consumer = Just c -> (wanted : Bool) ->
      Elem wanted (dependencies (componentProvisions provider)) -> Elem wanted (dependencies (componentDependencies consumer)) -> LT p c
    noDependency _ (MkComponent (MkCoeffectSpec [] _) _ _) _ _ _ _ _ _ needed = absurd needed
    noDependency _ (MkComponent (MkCoeffectSpec (_ :: _) _) _ _) _ _ _ ranked _ _ _ = absurd (nothingIsNotJust ranked)

||| Host work really follows the arbitrary finite tag program; the native
||| checks, not this constructor, establish that a given set can coexist.
public export
siblingProgram : List Nat -> Component Bool (\key => Unit) Unit String
siblingProgram tags = MkComponent (MkCoeffectSpec [] UniqueNil) (MkCoeffectSpec [] UniqueNil)
  (map registeredStep tags)
