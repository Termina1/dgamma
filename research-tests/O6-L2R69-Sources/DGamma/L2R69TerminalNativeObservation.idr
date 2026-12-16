module DGamma.L2R69TerminalNativeObservation

import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R18ReleaseInterval
import DGamma.L2R32PhysicalCuts
import DGamma.L2R4OrdinalObservation
import DGamma.L2R7CatalogBirth
import DGamma.Metatheory
import Data.Maybe
import Data.Nat

%default total
%unbound_implicits off

||| On the suffix side of a singleton append, an occurrence has the
||| exact full terminal action (including any inserted component).
||| The result uses the occurrence's own suffix decomposition.
export
0 terminalNativeObservation : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, pivot, final : SystemState name key value world error} ->
  (past : Transitions initial pivot) -> (last : Transition pivot final) ->
  {action : Action name key value world error} ->
  (occ : LocatedActionOccurrence action (appendTransitions past (MoreTransitions last NoTransitions))) ->
  (site : NativeSuffixLocation name key world error value past (MoreTransitions last NoTransitions) occ) ->
  (locatedActionOrdinal occ = transitionCount past, action = transitionAction last)
terminalNativeObservation past last occ site =
  (trans (sym (cong transitionCount (prefixSplit site)))
      (trans (releaseAppendCount past (between site)) (trans (cong (transitionCount past +) zero) (plusZeroRightNeutral (transitionCount past)))),
   sym (justInjective (replace {p = \n => nativeActionAt (MoreTransitions last NoTransitions) n = Just action}
      zero (occurrenceObserved local))))
  where
    0 local : LocatedActionOccurrence action (MoreTransitions last NoTransitions)
    local = MkLocatedActionOccurrence (actionBeforeState occ) (actionAfterState occ) (between site)
      (locatedTransition occ) (afterActionOccurrence occ) (locatedAction occ) (suffixSplit site)

    0 zero : transitionCount (between site) = Z
    zero = atOrigin (transitionCount (between site)) (locatedBirthBound local)
      where
        0 atOrigin : (n : Nat) -> (0 bounded : LT n 1) -> n = 0
        atOrigin Z bounded = Refl
        atOrigin (S n) bounded = absurd (fromLteSucc bounded)
