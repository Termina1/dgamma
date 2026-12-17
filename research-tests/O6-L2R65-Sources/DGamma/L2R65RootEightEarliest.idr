module DGamma.L2R65RootEightEarliest

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R41ReleasePhase
import DGamma.L2R53Publisher
import DGamma.L2R60NativeRemovalPrefix
import DGamma.L2R63NativePrefixAvailability
import DGamma.L2R63FirstCompatibleCut
import DGamma.L2R65ChildBirth
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ChildRelease
import DGamma.L2R65ChildBlocksBeforeRemove
import DGamma.L2R65RootEightTape
import DGamma.L2R65RootEightOccurrence
import DGamma.L2R65OccupiedCutLeast
import DGamma.L2R65CheckedRootFree

%default total
%unbound_implicits off

||| Root8's actual birth is at its least compatible position on the
||| whole supplied prefix, since crossing the last Child7 Remove from
||| any earlier cut includes a declaration-blocked state.
export
0 rootEightEarliest : {opened, first : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {birth : ChildBirth opened} -> {finish : OwnerFinished birth} -> (release : ChildRelease finish) ->
  (past : Transitions first (MkSystemState (releaseWorld release) (releaseCells release))) ->
  (born : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (MkSystemState (releaseWorld release) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells release)))
    (OInsert 8 Root (publishingRoot True)) OInsertTag) ->
  EarliestAvailableRootBirth Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (appendTransitions (appendTransitions past (nativeRemovalPrefix (childRoute release))) (rootEightTape born))
    8 (publishingRoot True) (rootEightOccurrence (appendTransitions past (nativeRemovalPrefix (childRoute release))) born)
rootEightEarliest {first} release past born = onReleaseHead Claim (childRoute release)
  (\removed, tail => onReleaseBoundary (\remainder => Claim (ReleaseStep 7 removed remainder)) tail
    (\roots => certify (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 7) ORemoveTag removed)))
  where
    Cells : Type
    Cells = Registry Nat Bool (\_ => Unit) Unit String

    before, after : SystemState Nat Bool (\_ => Unit) Unit String
    before = MkSystemState (releaseWorld release) (releaseCells release)
    after = MkSystemState (releaseWorld release) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells release))

    0 At : (history : Transitions first after) -> Type
    At history = EarliestAvailableRootBirth Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
      (appendTransitions history (rootEightTape born)) 8 (publishingRoot True) (rootEightOccurrence history born)

    0 Claim : ReleaseRoute {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
      (fst fixtureDictionaries) (snd fixtureDictionaries) (releaseWorld release) (releaseCells release) [7] [] after -> Type
    Claim route = At (appendTransitions past (nativeRemovalPrefix route))

    0 count : {source : SystemState Nat Bool (\_ => Unit) Unit String} -> (lead : Transitions source before) ->
      (step : Transition before after) -> transitionCount (appendTransitions lead (MoreTransitions step NoTransitions)) = S (transitionCount lead)
    count NoTransitions step = Refl
    count (MoreTransitions edge rest) step = cong S (count rest step)

    0 certify : (step : Transition before after) -> At (appendTransitions past (MoreTransitions step NoTransitions))
    certify step = case occupiedCutLeast (fst fixtureDictionaries) (snd fixtureDictionaries) (publishingRoot True) past step
      (childBlocksBeforeRemove release) (checkedRootFree (fst fixtureDictionaries) (snd fixtureDictionaries) 8 (publishingRoot True)
        after (earlyApplicationFinal born) (earlyApplicationChecked born)) of
      (_, current, earliest) => MkEarliestAvailableRootBirth
        (nativePrefixAvailability (appendTransitions past (MoreTransitions step NoTransitions)))
        (replace {p = \n => rootCutCompatible Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
          (publishingRoot True) n (nativePrefixAvailability (appendTransitions past (MoreTransitions step NoTransitions))) = True}
          (sym (count past step)) current)
        (\i, strict => earliest i (replace {p = LT i} (count past step) strict))
