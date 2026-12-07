module DGamma.R213LeftAttachmentPassage

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213ProvisionSource
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionBlocks
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Another single honest original: keep the complete left attached block
||| but end with the selected right core's child removal (no right tail).
||| This is built from literal native segments and the true right Begin.
public export
0 r213LeftOnlyPlan : LicensedActions r174ProvisionProtocol (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
  (r213PairCut 0) (r213PairCut 15)
r213LeftOnlyPlan = licensedAppend r213PairPrefix
  (LicensedHead {next = r213PairCut 3} (LBegin 4) LBeginTag Refl ()
    (licensedAppend r213PairLeftCore (licensedAppend r213PairLeftTail
      (LicensedHead {next = r213PairCut 11} (LBegin 0) LBeginTag Refl () r213PairRightCore))))

||| Native early right Begin from the last left-tail control's source, then
||| real ORemove of the left forced root. This is a local passage, not a
||| claimed globally sanctioned swapped replay. Its initial source is the
||| actual cut of r213LeftOnlyPlan (left selected child was retired/removed).
public export
0 r213LeftTailControlPassage : Transitions (r213PairCut 9) (r213PairCut 11)
r213LeftTailControlPassage =
  MoreTransitions (Fired (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (LBegin 0) LBeginTag Refl)
    (MoreTransitions (Fired {before = beforeRemove} (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
      (ORemove 6) ORemoveTag Refl) NoTransitions)
  where
    beforeRemove : SystemState Nat ToyKey ToyValue ToyRuntime String
    beforeRemove = MkSystemState (MkToyRuntime False False)
      (replaceBinding @{the (DecEq Nat) %search} 0
        (setFiberLifecycle (freshFiber r174ProvisionParent Root) (Reloading [r174ProvisionParentStep] id EmptyView))
        (registry (r213PairCut 9)))

||| The original adjacent O/A cells and the A/O passage are checked between
||| exactly the same state indices, with source ordinals from this one-sided
||| word. No assumption of external-root commutation is made.
public export
0 r213LeftTailPassageWords :
  (rawClosingActionAt Nat ToyKey ToyRuntime String ToyValue 9 (licensedTrace r213LeftOnlyPlan) = Just (ORemove 6),
   rawClosingActionAt Nat ToyKey ToyRuntime String ToyValue 10 (licensedTrace r213LeftOnlyPlan) = Just (LBegin 0),
   rawClosingActionAt Nat ToyKey ToyRuntime String ToyValue 0 r213LeftTailControlPassage = Just (LBegin 0),
   rawClosingActionAt Nat ToyKey ToyRuntime String ToyValue 1 r213LeftTailControlPassage = Just (ORemove 6))
r213LeftTailPassageWords = (Refl, Refl, Refl, Refl)

||| This alternate native one-sided source ends with the original right
||| selected core, not a second nonempty forced tail.
public export
0 r213LeftOnlyBoundary :
  (RegistrationDiscipline r174ProvisionProtocol (the (DecEq Nat) %search) (licensedTrace r213LeftOnlyPlan),
   ActorLifecycleCore (the (DecEq Nat) %search) 0 (licensedTrace r213PairRightCore),
   supportedActiveAt @{the (DecEq Nat) %search} 4 (r213PairCut 15) = True,
   supportedActiveAt @{the (DecEq Nat) %search} 0 (r213PairCut 15) = True,
   quiet @{the (DecEq Nat) %search} @{the (DecEq ToyKey) %search} (r213PairCut 15) = True)
r213LeftOnlyBoundary = (checkedLicensedDiscipline r213LeftOnlyPlan Refl, fst r213PairRightGrammar, Refl, Refl, Refl)
