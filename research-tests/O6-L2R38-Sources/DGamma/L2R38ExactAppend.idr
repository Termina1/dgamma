module DGamma.L2R38ExactAppend

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R36InputCursor
import Data.DPair
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| A singleton checked lifecycle appended to both prior paths. Neither
||| path parameter is a word: both are physical dependent transitions.
||| The public cursor equates its two stored paths to these exact appends.
public export
record PhysicalLeafAppend {0 aCut, bCut : SystemState Nat Bool (\key => Unit) Unit String}
  (0 actor : Nat)
  (0 original : Transitions (siblingState 0) aCut)
  (0 reached : Transitions (siblingState 0) bCut) where
  constructor MkPhysicalLeafAppend
  afterOriginalLeaf : SystemState Nat Bool (\key => Unit) Unit String
  afterReachedLeaf : SystemState Nat Bool (\key => Unit) Unit String
  originalLeaf : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [actor] aCut afterOriginalLeaf
  reachedLeaf : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [actor] bCut afterReachedLeaf
  appendedExact : ExactInputCursor (fst fixtureDictionaries)
    (appendTransitions original (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) originalLeaf))
    (appendTransitions reached (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) reachedLeaf))

||| Use the exact-cursor append law, retaining its path equalities, rather
||| than converting back to a checked cursor with only common inputs.
export
0 appendPhysicalLeaf : {0 actor : Nat} ->
  {0 aCut, bCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} ->
  {0 reached : Transitions (siblingState 0) bCut} ->
  (prior : ExactInputCursor (fst fixtureDictionaries) original reached) ->
  (left : (aEnd : SystemState Nat Bool (\key => Unit) Unit String **
    EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [actor] aCut aEnd)) ->
  (right : (bEnd : SystemState Nat Bool (\key => Unit) Unit String **
    EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [actor] bCut bEnd)) ->
  PhysicalLeafAppend actor original reached
appendPhysicalLeaf prior (aEnd ** abLife) (bEnd ** baLife) =
  MkPhysicalLeafAppend aEnd bEnd abLife baLife
    (extendExactInputByLife (fst fixtureDictionaries) (snd fixtureDictionaries) prior abLife baLife)
