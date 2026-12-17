module DGamma.L2R65FreshRanks

import Data.List
import DGamma.Coeffects
import DGamma.Calculus

%default total
%unbound_implicits off

||| Local protocol domain: dependency-free executing providers at 0,
||| False-dependent no-provision owners at 1, passive True leaves at 2.
||| No global rank coverage of the historical R54 prefix is asserted.
public export
freshRank : Component Bool (\_ => Unit) Unit String -> Maybe Nat
freshRank (MkComponent (MkCoeffectSpec [] _) _ (_ :: _)) = Just 0
freshRank (MkComponent (MkCoeffectSpec [] _) (MkCoeffectSpec [True] _) []) = Just 2
freshRank (MkComponent (MkCoeffectSpec [False] _) (MkCoeffectSpec [] _) _) = Just 1
freshRank _ = Nothing
