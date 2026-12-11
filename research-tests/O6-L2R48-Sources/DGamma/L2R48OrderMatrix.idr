module DGamma.L2R48OrderMatrix

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import Data.Bool
import Data.Nat
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R39ReachedWindows
import DGamma.L2R47Order
import DGamma.L2R48BoundWindows

%default total
%unbound_implicits off


||| A single nominal choice used by both the table and consumers. The
||| chooser is structural over Elem, not an equality of named windows.
export
0 selectPhysicalFour : {0 first, end : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 tape : Transitions first end} ->
  (z : LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0 tape) -> (c : LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 3 tape) ->
  (f : LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 4 tape) -> (g : LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 5 tape) ->
  (n : Nat) -> Elem n [0,3,4,5] -> LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) n tape
selectPhysicalFour {tape} z c f g n site =
  choose (\a => LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) a tape) [0,3,4,5] (z, (c, (f, (g, ())))) site
  where
    0 Cells : (Nat -> Type) -> List Nat -> Type
    Cells family [] = Unit
    Cells family (x :: tail) = (family x, Cells family tail)
    0 choose : (family : Nat -> Type) -> (names : List Nat) -> Cells family names -> Elem n names -> family n
    choose family [] xs absent = absurd absent
    choose family (_ :: _) (here, _) Here = here
    choose family (_ :: remaining) (_, rest) (There pos) = choose family remaining rest pos

||| Compose two physical gap witnesses around the very same middle
||| block. Append its full Begin+body; never cancel or identify proofs.
export
0 composePhysicalBlockOrder :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {0 first, end : SystemState name key value world error} ->
  {0 tape : Transitions first end} -> {0 eo, mi, la : name} ->
  (early : LocatedOpenEpisodeBlock name key world error value ne ke eo tape) ->
  (middle : LocatedOpenEpisodeBlock name key world error value ne ke mi tape) ->
  (late : LocatedOpenEpisodeBlock name key world error value ne ke la tape) ->
  (em : BlockBefore name key world error value ne ke tape eo mi early middle) ->
  (ml : BlockBefore name key world error value ne ke tape mi la middle late) ->
  BlockBefore name key world error value ne ke tape eo la early late
composePhysicalBlockOrder early middle late em ml =
  MkBlockBefore (appendTransitions toMiddle (betweenBlocks ml))
    (trans (blocksOrderedInGlobal ml)
      (trans (cong (\segment => appendTransitions segment (appendTransitions (betweenBlocks ml) lateBegin)) middleExact)
        (trans (appendTransitionsAssociative earlyThrough toMiddle (appendTransitions (betweenBlocks ml) lateBegin))
          (cong (appendTransitions earlyThrough)
            (sym (appendTransitionsAssociative toMiddle (betweenBlocks ml) lateBegin))))))
  where
    0 earlyThrough : Transitions first (blockEnd early)
    earlyThrough = appendTransitions (traceBeforeBlock early)
      (MoreTransitions (beginTransition (blockOpening early)) (blockBody early))
    0 middleBegin : Transitions (blockPreStart middle) (blockStart middle)
    middleBegin = MoreTransitions (beginTransition (blockOpening middle)) NoTransitions
    0 middleRun : Transitions (blockPreStart middle) (blockEnd middle)
    middleRun = MoreTransitions (beginTransition (blockOpening middle)) (blockBody middle)
    0 lateBegin : Transitions (blockPreStart late) (blockStart late)
    lateBegin = MoreTransitions (beginTransition (blockOpening late)) NoTransitions
    0 toMiddle : Transitions (blockEnd early) (blockEnd middle)
    toMiddle = appendTransitions (betweenBlocks em) middleRun
    0 middleExact : appendTransitions (traceBeforeBlock middle) middleRun = appendTransitions earlyThrough toMiddle
    middleExact = trans (sym (appendTransitionsAssociative (traceBeforeBlock middle) middleBegin (blockBody middle)))
      (trans (cong (\segment => appendTransitions segment (blockBody middle)) (blocksOrderedInGlobal em))
        (trans (appendTransitionsAssociative earlyThrough (appendTransitions (betweenBlocks em) middleBegin) (blockBody middle))
          (cong (appendTransitions earlyThrough)
            (appendTransitionsAssociative (betweenBlocks em) middleBegin (blockBody middle)))))
