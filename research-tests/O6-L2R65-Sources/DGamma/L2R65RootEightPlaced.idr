module DGamma.L2R65RootEightPlaced

import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R41ReleasePhase
import DGamma.L2R53Publisher
import DGamma.L2R60NativeRemovalPrefix
import DGamma.L2R64FalseObserver
import DGamma.L2R65YieldingOwner
import DGamma.L2R65OwnerArrival
import DGamma.L2R65ChildBirth
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ChildRelease
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65ChildReleaseLead
import DGamma.L2R65RootEightTape
import DGamma.L2R65RootEightOccurrence
import DGamma.L2R65RootEightBundle
import DGamma.L2R65FreshActorCore
import DGamma.L2R65AttachedBodyTape
import DGamma.L2R65LocatedAttached

%default total
%unbound_implicits off

||| Genuine production ATTACH membership at the first/root-only ordinal
||| of this exact native bundle; not an arbitrary supplied tag or offset.
export
0 rootEightPlaced : {start, first : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (episode : ReleasedEpisode start provider) ->
  (prior : Transitions first (ownerBorn (arrival episode))) -> (0 quiet : NoLifecycleBy 6 prior) ->
  (born : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))))
    (OInsert 8 Root (publishingRoot True)) OInsertTag) ->
  AttachedBundleOccurrence Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (appendTransitions prior (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
      (LBegin 6) LBeginTag (earlyApplicationChecked (opening episode)))
      (appendTransitions (attachedBodyTape episode born) NoTransitions)))
    (OInsert 8 Root (publishingRoot True))
    (transitionCount prior + S (transitionCount (appendTransitions (childReleaseLead episode) (nativeRemovalPrefix (childRoute (released episode))))))
rootEightPlaced episode prior quiet born = MkAttachedBundleOccurrence 6 (freshLocatedAttached episode prior quiet born)
  (MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))))
  (appendTransitions (childReleaseLead episode) (nativeRemovalPrefix (childRoute (released episode))))
  (freshActorCore episode) (rootEightTape born) (rootEightBundle episode born) Refl
  (rootEightOccurrence NoTransitions born) ordinal Refl (sym (plusZeroRightNeutral ordinal)) (reflexive) (ltPlusOne ordinal)
  where
    ordinal : Nat
    ordinal = transitionCount prior + S (transitionCount (appendTransitions (childReleaseLead episode) (nativeRemovalPrefix (childRoute (released episode)))))

    0 ltPlusOne : (n : Nat) -> LT n (n + 1)
    ltPlusOne Z = LTESucc LTEZero
    ltPlusOne (S n) = LTESucc (ltPlusOne n)
