module DGamma.L2R38AppendChildTiming

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R18ReleaseInterval
import DGamma.L2R33AppendedLocations
import DGamma.L2R33LocatedPrefix
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35SurvivingBirth
import DGamma.L2R36ChildSplice
import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift the complete birth/ordinal/freshness payload through a physical
||| suffix. Old own-life sites retain their exact prefixes; new sites
||| are after the cut that already contains the generated birth.
export
0 appendSurvivingChildTiming : {0 cut, end : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 child, parent : Nat} ->
  (past : Transitions (siblingState 0) cut) -> (tail : Transitions cut end) ->
  (0 before : SurvivingChildTiming child parent past) ->
  SurvivingChildTiming child parent (appendTransitions past tail)
appendSurvivingChildTiming {child} {parent} past tail (comp ** birth ** (fresh, earlier)) =
  case carryGeneratedRegistration tail birth of
    (carried ** (ordinal, cutSame)) => (comp ** carried **
      (replace {p = \pos => lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String}
        {value = \k => Unit} @{fst fixtureDictionaries} child (registry pos) = Nothing} (sym cutSame) fresh,
       \action, life, lifecycle, owner => replace {p = \slot => LT slot (locatedActionOrdinal life)}
         (sym ordinal) (observeLife action life lifecycle owner)))
  where
    0 birthInPast : LT (registrationOrdinal birth) (transitionCount past)
    birthInPast = replace {p = LT (registrationOrdinal birth)}
      (trans (plusSuccRightSucc (registrationOrdinal birth) (transitionCount (afterRegistration birth)))
        (trans (sym (releaseAppendCount (beforeRegistration birth)
          (MoreTransitions (registrationTransition birth) (afterRegistration birth))))
          (cong transitionCount (registrationDecomposition birth))))
      (LTESucc (lteAddRight (registrationOrdinal birth)))
    0 observeLife : (a : Action Nat Bool (\key => Unit) Unit String) ->
      (life : LocatedActionOccurrence a (appendTransitions past tail)) ->
      isLifecycleAction a = True -> actionOwner a = child ->
      LT (registrationOrdinal birth) (locatedActionOrdinal life)
    observeLife a life lifecycle owner = case classifyNativeAppend past tail life of
      Left old => earlier a (prefixLocatedAction life old) lifecycle owner
      Right new => transitive birthInPast new
