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
