module DGamma.L2R53NativePublisher

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4ProgressNoDeadlock
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R24SingletonFinish
import DGamma.L2R53Publisher
import DGamma.L2R53PublishingStepReadback
import DGamma.L2R53TotalChecker

%default total
%unbound_implicits off

||| A singleton publisher life carries both checked edges and the exact
||| active owned-table readback for the fiber in its reached registry.
public export
record PublishedRootLife (actor : Nat) (key : Bool)
    (start : SystemState Nat Bool (\_ => Unit) Unit String) where
  constructor MkPublishedRootLife
  pubOpened : SystemState Nat Bool (\_ => Unit) Unit String
  pubEnd : SystemState Nat Bool (\_ => Unit) Unit String
  0 pubBegan : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LBegin actor) start =
    Just (LBeginTag, pubOpened)
  0 pubFinished : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance actor) pubOpened =
    Just (LFinishTag, pubEnd)
  pubCell : Fiber Nat Bool (\_ => Unit) Unit String
  0 pubFound : lookupFiber @{fst fixtureDictionaries} actor (registry pubEnd) = Just pubCell
  0 pubActive : isActive (fiberLifecycle pubCell) = True
  0 pubKey : lookupBinding @{snd fixtureDictionaries} key (ownedValues (fiberTable pubCell)) = Just ()
  0 pubTotal : TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
    (MoreTransitions (Fired {before = start} {afterState = pubOpened}
      (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin actor) LBeginTag pubBegan)
      (MoreTransitions (Fired {before = pubOpened} {afterState = pubEnd}
        (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance actor) LFinishTag pubFinished) NoTransitions))
