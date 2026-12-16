module DGamma.L2R81PhaseReleaseCheckPrefix

import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality
import DGamma.L2R10PhaseScan

%default total
%unbound_implicits off

||| The phase check stops at the observed release slot. If that slot is
||| in the shared event prefix, an arbitrary later tape cannot affect it.
export
0 phaseReleaseCheckPrefix : {name : Type} -> (ne : DecEq name) -> (actor : name) ->
  (slot : Nat) -> (events, later : List (Maybe name, Bool)) -> (0 early : LT slot (length events)) ->
  phaseReleaseCheck ne actor 0 slot False (events ++ later) = phaseReleaseCheck ne actor 0 slot False events
phaseReleaseCheckPrefix {name} ne actor slot events later early = walk events 0 slot slot Refl False early
  where
    0 self : (n : Nat) -> ((==) @{the (Eq Nat) %search} n n) = True
    self Z = Refl
    self (S n) = self n

    0 walk : (pre : List (Maybe name, Bool)) -> (offset, distance, release : Nat) ->
      (0 at : offset + distance = release) -> (seen : Bool) -> (0 inside : LT distance (length pre)) ->
      phaseReleaseCheck ne actor offset release seen (pre ++ later) = phaseReleaseCheck ne actor offset release seen pre
    walk [] offset distance release at seen inside = absurd inside
    walk (event :: rest) offset Z release at seen inside =
      rewrite sym at in rewrite plusZeroRightNeutral offset in rewrite self offset in Refl
    walk (event :: rest) offset (S distance) release at seen (LTESucc inside) =
      observed ((==) @{the (Eq Nat) %search} offset release) Refl
      where
        0 observed : (match : Bool) -> (0 exact : ((==) @{the (Eq Nat) %search} offset release) = match) ->
          phaseReleaseCheck ne actor offset release seen ((event :: rest) ++ later) =
          phaseReleaseCheck ne actor offset release seen (event :: rest)
        observed True exact = rewrite exact in Refl
        observed False exact = rewrite exact in walk rest (S offset) distance release (trans (plusSuccRightSucc offset distance) at)
          (maybe False (\owner => isYes (decEq @{ne} actor owner)) (fst event) && (seen || snd event)) inside
