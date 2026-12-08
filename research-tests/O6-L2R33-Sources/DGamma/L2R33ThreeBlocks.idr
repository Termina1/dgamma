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
