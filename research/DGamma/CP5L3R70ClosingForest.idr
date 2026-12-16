module DGamma.CP5L3R70ClosingForest

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureKey
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

public export
ForestComponent : Type
ForestComponent = Component Void (const Unit) Unit Void

public export
ForestState : Type
ForestState = SystemState Nat Void (const Unit) Unit Void

public export
ForestAction : Type
ForestAction = Action Nat Void (const Unit) Unit Void

public export
forestNames : DecEq Nat
forestNames = %search

public export
forestKeys : DecEq Void
forestKeys = %search

public export
forestEmpty : ForestState
forestEmpty = MkSystemState () emptyContext

public export
forestIdentity : Maybe Nat -> StepEffect Void (const Unit) Unit Void [] emptySpec
forestIdentity tag = MkStepEffect tag
  (\NoDepValues, before => Right (before, id))
  (\NoDepValues, before, after, inverse, returned, canonical =>
    replace {p = \outcome => case outcome of
      Left _ => Unit
      Right (next, undo) => undo (normalizeLocal emptySpec next) = before}
      returned canonical)

||| The two external roots have different program lengths, but share the
||| same initial registration. A retired root diverts before its next step.
public export
forestShort : ForestComponent
forestShort = MkComponent emptySpec emptySpec [forestIdentity (Just 0), forestIdentity Nothing]

public export
forestLong : ForestComponent
forestLong = MkComponent emptySpec emptySpec [forestIdentity (Just 0), forestIdentity Nothing, forestIdentity Nothing]

public export
forestMiddle : ForestComponent
forestMiddle = MkComponent emptySpec emptySpec [forestIdentity (Just 1)]

public export
forestLeaf : ForestComponent
forestLeaf = MkComponent emptySpec emptySpec []

public export
forestRoot : Bool -> Nat
forestRoot False = 0
forestRoot True = 1

||| Same orchestration on roots and the same two stamped generated controls.
||| Only the closing root episode moves to a different root. Neither trace
||| removes the grandchild, so their withdrawn intermediate nodes are not
||| vestigial by the existing (childless) Lemma 57 endpoint test.
public export
forestWord : Bool -> List ForestAction
forestWord side =
  [ OInsert 0 Root forestShort, OInsert 1 Root forestLong,
    LBegin (forestRoot side), OInsert 2 (ChildOf (forestRoot side)) forestMiddle,
    LAdvance (forestRoot side), LBegin 2, OInsert 3 (ChildOf 2) forestLeaf,
    LAdvance 2, ORetire 3, ORetire 2, LLeave 2, LUnload 2,
    ORetire 0, ORetire 1, LDivert (forestRoot side), LUnload (forestRoot side) ]

public export
0 acceptForest : {0 a : Type} -> (observed : Maybe a) -> (0 success : isJust observed = True) -> a
acceptForest (Just x) _ = x
acceptForest Nothing Refl impossible

public export
0 forestRun : (side : Bool) -> (end : ForestState ** tape : Transitions forestEmpty end **
  L3R7CheckedWord forestNames forestKeys (forestWord side) tape)
forestRun False = acceptForest (l3r7ExecuteWord forestNames forestKeys forestEmpty (forestWord False)) Refl
forestRun True = acceptForest (l3r7ExecuteWord forestNames forestKeys forestEmpty (forestWord True)) Refl

public export
0 forestFinal : Bool -> ForestState
forestFinal side = DPair.fst (forestRun side)

public export
0 forestTrace : (side : Bool) -> Transitions forestEmpty (forestFinal side)
forestTrace side = DPair.fst (DPair.snd (forestRun side))

public export
0 forestLabels : (side : Bool) -> L3R7CheckedWord forestNames forestKeys (forestWord side) (forestTrace side)
forestLabels side = DPair.snd (DPair.snd (forestRun side))

public export
0 forestLookup : Bool -> Nat -> Maybe (Fiber Nat Void (const Unit) Unit Void)
forestLookup side n = lookupFiber @{forestNames} n (registry (forestFinal side))

public export
0 forestShape : Bool -> Nat -> Maybe (Nat, Parent Nat)
forestShape side n = map (\fiber => (length (componentProgram (fiberComponent fiber)), fiberParent fiber))
  (forestLookup side n)

export
0 forestRightShapes : (n : Nat) -> forestShape True n = case n of
  Z => Just (2, Root)
  S Z => Just (3, Root)
  S (S Z) => Just (1, ChildOf 1)
  S (S (S Z)) => Just (0, ChildOf 2)
  S (S (S (S _))) => Nothing
forestRightShapes Z = Refl
forestRightShapes (S Z) = Refl
forestRightShapes (S (S Z)) = Refl
forestRightShapes (S (S (S Z))) = Refl
forestRightShapes (S (S (S (S _)))) = Refl

export
0 forestLeftMiddlePresent : isJust (forestLookup False 2) = True
forestLeftMiddlePresent = Refl

export
0 forestLeftRootPresent : isJust (forestLookup False 0) = True
forestLeftRootPresent = Refl

export
0 forestLeftMiddleChildful : hasChild {key = Void} {value = const Unit} {world = Unit} {error = Void}
  @{forestNames} 2 (registry (forestFinal False)) = True
forestLeftMiddleChildful = Refl

export
0 forestLeftRootChildful : hasChild {key = Void} {value = const Unit} {world = Unit} {error = Void}
  @{forestNames} 0 (registry (forestFinal False)) = True
forestLeftRootChildful = Refl
