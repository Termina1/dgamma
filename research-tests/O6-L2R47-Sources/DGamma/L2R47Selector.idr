module DGamma.L2R47Selector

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
import DGamma.L2R16AnchorStates
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R35LeafSuffix
import DGamma.L2R33NativeCoverage
import DGamma.L2R39ReleaseCoverage
import DGamma.L2R39ParentStem
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R44CanonicalRun
import DGamma.L2R45Source
import DGamma.L2R45Call
import DGamma.L2R45Survivor
import DGamma.L2R45Roots
import DGamma.L2R39ReachedWindows
import DGamma.L2R35OriginalSupport
import DGamma.L2R47LeafWindows
import DGamma.L2R47ParentWindow
import DGamma.L2R47Order
import DGamma.L2R47Route

%default total
%unbound_implicits off

||| Select an obtained window using only a position in the physical
||| roster. The lookup loop is abstract over the selected family.
export
0 returnedWindowAt : (n : Nat) -> Elem n [0,3,4,5] ->
  LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) n canonicalRootsTape
returnedWindowAt n pos = choose
  (\a => LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) a canonicalRootsTape)
  [0,3,4,5] (returnedParentWindow, (returnedChild3Window, (returnedRoot4Window, (returnedRoot5Window, ())))) pos
  where
    0 AtEach : (Nat -> Type) -> List Nat -> Type
    AtEach family [] = Unit
    AtEach family (x :: next) = (family x, AtEach family next)
    0 choose : (family : Nat -> Type) -> (roster : List Nat) -> AtEach family roster -> Elem n roster -> family n
    choose family [] xs absent = absurd absent
    choose family (_ :: _) (here, _) Here = here
    choose family (_ :: later) (_, remaining) (There p) = choose family later remaining p
