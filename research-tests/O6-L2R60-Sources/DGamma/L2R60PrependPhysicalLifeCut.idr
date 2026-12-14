module DGamma.L2R60PrependPhysicalLifeCut

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R60PhysicalLifeCut

%default total
%unbound_implicits off

||| The physical prefix shift leaves the original checked pair and suffix
||| intact; it does not reconstruct either lifecycle action.
export
0 prependPhysicalLifeCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} ->
  {first, middle, last : SystemState name key value world error} ->
  (past : Transitions first middle) -> {tail : Transitions middle last} ->
  PhysicalLifeCut ne ke actor tail -> PhysicalLifeCut ne ke actor (appendTransitions past tail)
prependPhysicalLifeCut {ne} {ke} {actor} past (MkPhysicalLifeCut start opened through earlier suffix began ended whole) =
  MkPhysicalLifeCut start opened through (appendTransitions past earlier) suffix began ended
    (trans (cong (appendTransitions past) whole) (sym (appendTransitionsAssociative past earlier
      (MoreTransitions (Fired {before = start} {afterState = opened} ne ke (LBegin actor) LBeginTag began)
        (MoreTransitions (Fired {before = opened} {afterState = through} ne ke (LAdvance actor) LFinishTag ended) suffix)))))
