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


||| Build every finite row from adjacent native cuts. Nonadjacent
||| pairs retain the intervening actual life traces and the parent tail.
export
0 matrixFromNativeCuts : {0 source, cut0, cut3, cut4, end : SystemState Nat Bool (\key => Unit) Unit String} ->
  (prefix0 : Transitions source cut0) -> (life3 : Transitions cut0 cut3) ->
  (life4 : Transitions cut3 cut4) -> (life5 : Transitions cut4 end) ->
  (z : LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (appendTransitions (appendTransitions (appendTransitions prefix0 life3) life4) life5)) ->
  (c : WindowAtNativeCuts 3 (appendTransitions (appendTransitions (appendTransitions prefix0 life3) life4) life5) prefix0 (appendTransitions prefix0 life3)) ->
  (f : WindowAtNativeCuts 4 (appendTransitions (appendTransitions (appendTransitions prefix0 life3) life4) life5) (appendTransitions prefix0 life3) (appendTransitions (appendTransitions prefix0 life3) life4)) ->
  (g : WindowAtNativeCuts 5 (appendTransitions (appendTransitions (appendTransitions prefix0 life3) life4) life5) (appendTransitions (appendTransitions prefix0 life3) life4) (appendTransitions (appendTransitions (appendTransitions prefix0 life3) life4) life5)) ->
  (afterZ : Transitions (blockEnd z) cut0) ->
  (0 nextCut : prefix0 = appendTransitions (DPair.snd (windowThroughCut z)) afterZ) ->
  PositionalTable (the (List Nat) [0,3,4,5])
    (Right (\x, y, p, q => BlockBefore Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (appendTransitions (appendTransitions (appendTransitions prefix0 life3) life4) life5) x y ((selectPhysicalFour z (placedWindow c) (placedWindow f) (placedWindow g)) x p) ((selectPhysicalFour z (placedWindow c) (placedWindow f) (placedWindow g)) y q)))
matrixFromNativeCuts prefix0 life3 life4 life5 z c f g afterZ nextCut =
  ExtendPositionMatrix
    (ExtendPositionRow gap03 (ExtendPositionRow gap04 (ExtendPositionRow gap05 EmptyPositionRow)))
    (ExtendPositionMatrix
      (ExtendPositionRow gap34 (ExtendPositionRow gap35 EmptyPositionRow))
      (ExtendPositionMatrix (ExtendPositionRow gap45 EmptyPositionRow)
        (ExtendPositionMatrix EmptyPositionRow EmptyPositionMatrix)))
  where
    0 zPost : Transitions source (blockEnd z)
    zPost = DPair.snd (windowThroughCut z)
    0 gap03 : BlockBefore Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (appendTransitions (appendTransitions (appendTransitions prefix0 life3) life4) life5) 0 3 z (placedWindow c)
    gap03 = orderByPhysicalGap z (placedWindow c) zPost prefix0 Refl (readsNativeStart c) afterZ nextCut
    0 gap34 : BlockBefore Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (appendTransitions (appendTransitions (appendTransitions prefix0 life3) life4) life5) 3 4 (placedWindow c) (placedWindow f)
    gap34 = orderByPhysicalGap (placedWindow c) (placedWindow f) (appendTransitions prefix0 life3) (appendTransitions prefix0 life3)
      (readsNativeThrough c) (readsNativeStart f) NoTransitions (sym (appendEmptyFuture (appendTransitions prefix0 life3)))
    0 gap45 : BlockBefore Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (appendTransitions (appendTransitions (appendTransitions prefix0 life3) life4) life5) 4 5 (placedWindow f) (placedWindow g)
    gap45 = orderByPhysicalGap (placedWindow f) (placedWindow g) (appendTransitions (appendTransitions prefix0 life3) life4) (appendTransitions (appendTransitions prefix0 life3) life4)
      (readsNativeThrough f) (readsNativeStart g) NoTransitions (sym (appendEmptyFuture (appendTransitions (appendTransitions prefix0 life3) life4)))
    0 gap04 : BlockBefore Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (appendTransitions (appendTransitions (appendTransitions prefix0 life3) life4) life5) 0 4 z (placedWindow f)
    gap04 = composePhysicalBlockOrder z (placedWindow c) (placedWindow f) gap03 gap34
    0 gap35 : BlockBefore Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (appendTransitions (appendTransitions (appendTransitions prefix0 life3) life4) life5) 3 5 (placedWindow c) (placedWindow g)
    gap35 = composePhysicalBlockOrder (placedWindow c) (placedWindow f) (placedWindow g) gap34 gap45
    0 gap05 : BlockBefore Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (appendTransitions (appendTransitions (appendTransitions prefix0 life3) life4) life5) 0 5 z (placedWindow g)
    gap05 = composePhysicalBlockOrder z (placedWindow c) (placedWindow g) gap03 gap35


||| Return the unique choice used to construct the matrix, with the
||| exact table indexed by that same choice rather than a new selector.
export
0 nominateByNativeCuts : {0 source, cut0, cut3, cut4, end : SystemState Nat Bool (\key => Unit) Unit String} ->
  (prefix0 : Transitions source cut0) -> (life3 : Transitions cut0 cut3) ->
  (life4 : Transitions cut3 cut4) -> (life5 : Transitions cut4 end) ->
  (z : LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (appendTransitions (appendTransitions (appendTransitions prefix0 life3) life4) life5)) ->
  (c : WindowAtNativeCuts 3 (appendTransitions (appendTransitions (appendTransitions prefix0 life3) life4) life5) prefix0 (appendTransitions prefix0 life3)) ->
  (f : WindowAtNativeCuts 4 (appendTransitions (appendTransitions (appendTransitions prefix0 life3) life4) life5) (appendTransitions prefix0 life3) (appendTransitions (appendTransitions prefix0 life3) life4)) ->
  (g : WindowAtNativeCuts 5 (appendTransitions (appendTransitions (appendTransitions prefix0 life3) life4) life5) (appendTransitions (appendTransitions prefix0 life3) life4) (appendTransitions (appendTransitions (appendTransitions prefix0 life3) life4) life5)) ->
  (afterZ : Transitions (blockEnd z) cut0) ->
  (0 nextCut : prefix0 = appendTransitions (DPair.snd (windowThroughCut z)) afterZ) ->
  (choose : ((n : Nat) -> Elem n [0,3,4,5] -> LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) n (appendTransitions (appendTransitions (appendTransitions prefix0 life3) life4) life5)) **
    PositionalTable (the (List Nat) [0,3,4,5])
    (Right (\x, y, p, q => BlockBefore Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (appendTransitions (appendTransitions (appendTransitions prefix0 life3) life4) life5) x y (choose x p) (choose y q))))
nominateByNativeCuts prefix0 life3 life4 life5 z c f g afterZ nextCut =
  (selectPhysicalFour z (placedWindow c) (placedWindow f) (placedWindow g) ** matrixFromNativeCuts prefix0 life3 life4 life5 z c f g afterZ nextCut)
