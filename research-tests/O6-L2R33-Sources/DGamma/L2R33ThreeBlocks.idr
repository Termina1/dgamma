module DGamma.L2R33ThreeBlocks

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Nat
import Decidable.Equality

import DGamma.L2R33ActivationReplay

import DGamma.L2R33BlockObservations

import DGamma.L2R33LeafBlocks

import DGamma.L2R33NativeCoverage

%default total
%unbound_implicits off

||| Three actually located blocks and all three physical order proofs.
public export
record ThreeBlocks {0 first, end : SystemState Nat Bool (\key => Unit) Unit String}
  (0 run : Transitions first end) where
  constructor MkThreeBlocks
  locatedParent0 : LocatedOpenEpisodeBlock Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0 run
  locatedLeaf4 : LocatedOpenEpisodeBlock Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 4 run
  locatedLeaf5 : LocatedOpenEpisodeBlock Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 5 run
  0 parentBefore4 : BlockBefore Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    run 0 4 locatedParent0 locatedLeaf4
  0 parentBefore5 : BlockBefore Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    run 0 5 locatedParent0 locatedLeaf5
  0 leaf4Before5 : BlockBefore Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    run 4 5 locatedLeaf4 locatedLeaf5

||| Select by the support membership's actual path, not by raw-name search.
public export
blockFromOrder : {0 first, end : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 run : Transitions first end} -> ThreeBlocks run -> (n : Nat) -> Elem n [0,4,5] ->
  LocatedOpenEpisodeBlock Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) n run
blockFromOrder {run} blocks n pos = choose [0,4,5] (locatedParent0 blocks :: locatedLeaf4 blocks :: locatedLeaf5 blocks :: []) pos
  where
    choose : (order : List Nat) -> All (\a => LocatedOpenEpisodeBlock Nat Bool Unit String (\k => Unit)
      (fst fixtureDictionaries) (snd fixtureDictionaries) a run) order -> Elem n order ->
      LocatedOpenEpisodeBlock Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) n run
    choose [] [] p = void (absurd p)
    choose (_ :: rest) (here :: later) Here = here
    choose (_ :: rest) (_ :: later) (There p) = choose rest later p

||| Every possible selected membership proof is handled by its actual list
||| path. Equalities of these concrete paths follow from disjoint Nat tags,
||| not from any general principle about equality of proofs.
export
0 blockOrderFromSupport : {0 first, end : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 run : Transitions first end} -> (blocks : ThreeBlocks run) ->
  (0 unique : UniqueKeys (the (List Nat) [0,4,5])) ->
  (lo, hi : Nat) -> (loIn : Elem lo [0,4,5]) -> (hiIn : Elem hi [0,4,5]) -> BeforeIn lo hi [0,4,5] ->
  BlockBefore Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) run lo hi
    (blockFromOrder blocks lo loIn) (blockFromOrder blocks hi hiIn)
blockOrderFromSupport {run} blocks unique lo hi loIn hiIn ordered = select ordered loIn hiIn
  where
    0 samePosition : {0 n : Nat} -> {0 order : List Nat} -> UniqueKeys order ->
      (p, q : Elem n order) -> p = q
    samePosition UniqueNil p q = void (absurd p)
    samePosition (UniqueCons apart rest) Here Here = Refl
    samePosition (UniqueCons apart rest) Here (There q) = void (apart q)
    samePosition (UniqueCons apart rest) (There p) Here = void (apart p)
    samePosition (UniqueCons apart rest) (There p) (There q) = cong There (samePosition rest p q)
    0 result : {l, h : Nat} -> Elem l [0,4,5] -> Elem h [0,4,5] -> Type
    result {l} {h} lp hp = BlockBefore Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) run l h
      (blockFromOrder blocks l lp) (blockFromOrder blocks h hp)
    0 zeroToFinal : {h : Nat} -> Elem h [5] -> (lp : Elem 0 [0,4,5]) -> (hp : Elem h [0,4,5]) -> result lp hp
    zeroToFinal Here lp hp = rewrite samePosition unique lp Here in
      rewrite samePosition unique hp (There (There Here)) in parentBefore5 blocks
    zeroToFinal (There absent) lp hp = void (absurd absent)
    0 zeroTo : {h : Nat} -> Elem h [4,5] -> (lp : Elem 0 [0,4,5]) -> (hp : Elem h [0,4,5]) -> result lp hp
    zeroTo Here lp hp = rewrite samePosition unique lp Here in
      rewrite samePosition unique hp (There Here) in parentBefore4 blocks
    zeroTo (There later) lp hp = zeroToFinal later lp hp
    0 fourTo : {h : Nat} -> Elem h [5] -> (lp : Elem 4 [0,4,5]) -> (hp : Elem h [0,4,5]) -> result lp hp
    fourTo Here lp hp = rewrite samePosition unique lp (There Here) in
      rewrite samePosition unique hp (There (There Here)) in leaf4Before5 blocks
    fourTo (There absent) lp hp = void (absurd absent)
    0 noOrder : {l, h : Nat} -> BeforeIn l h [5] -> Void
    noOrder (BeforeHere absent) = absurd absent
    noOrder (BeforeThere absent) = case absent of BeforeHere _ impossible; BeforeThere _ impossible
    0 fromSecond : {l, h : Nat} -> BeforeIn l h [4,5] -> (lp : Elem l [0,4,5]) -> (hp : Elem h [0,4,5]) -> result lp hp
    fromSecond (BeforeHere member) lp hp = fourTo member lp hp
    fromSecond (BeforeThere absent) lp hp = void (noOrder absent)
    0 select : {l, h : Nat} -> BeforeIn l h [0,4,5] -> (lp : Elem l [0,4,5]) -> (hp : Elem h [0,4,5]) -> result lp hp
    select (BeforeHere member) lp hp = zeroTo member lp hp
    select (BeforeThere later) lp hp = fromSecond later lp hp

||| Produce all three complete physical blocks in one extended run, using
||| the real parent block and the actual new leaf observations.
export
0 formThreeBlocks : {0 first, cut : SystemState Nat Bool (\key => Unit) Unit String} ->
  (past : Transitions first cut) ->
  (parent : LocatedOpenEpisodeBlock Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0 past) ->
  (0 coverage : LifecycleActorsCovered [0] past) -> (ext : LeafActivations cut) ->
  (0 obs : LeafBlockObservations ext) -> ThreeBlocks (appendTransitions past (activationTrace ext))
formThreeBlocks past parent coverage ext obs = MkThreeBlocks
  (appendOpenBlock parent (activationTrace ext) (noParentLifeInActivation ext) (final0Active obs))
  (leaf4Block past ext noEarly4 obs) (leaf5Block past ext noEarly5 obs)
  (parentBeforeLeaf4 past parent ext noEarly4 obs) (parentBeforeLeaf5 past parent ext noEarly5 obs)
  (DGamma.L2R33LeafBlocks.leaf4BeforeLeaf5 past ext noEarly4 noEarly5 obs)
  where
    0 noEarly4 : NoLifecycleBy 4 past
    noEarly4 = noOutsideActorLife absent coverage
      where
        0 absent : Not (Elem (the Nat 4) [0])
        absent Here impossible
        absent (There later) = absurd later
    0 noEarly5 : NoLifecycleBy 5 past
    noEarly5 = noOutsideActorLife absent coverage
      where
        0 absent : Not (Elem (the Nat 5) [0])
        absent Here impossible
        absent (There later) = absurd later
