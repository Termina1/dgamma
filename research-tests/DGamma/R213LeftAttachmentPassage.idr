module DGamma.R213LeftAttachmentPassage

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19OneSidedColumnsSpike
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

||| The selected block owns the native opening, the physical core-plus-tail,
||| installedness to its end, and all outside-lifecycle exclusions.
public export
0 r213LeftOnlyLeftBlock : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 4 (licensedTrace r213LeftOnlyPlan)
r213LeftOnlyLeftBlock = MkLocatedOpenEpisodeBlock (r213PairCut 2) (r213PairCut 3) (r213PairCut 10)
  (licensedTrace r213PairPrefix) (MkBeginStep Refl) (appendTransitions (licensedTrace r213PairLeftCore) (licensedTrace r213PairLeftTail))
  (InstalledStep (OInsert 5 (ChildOf 4) providerComponent) OInsertTag Refl _ Refl
    (InstalledStep (ORetire 5) ORetireTag Refl _ Refl
    (InstalledStep (LAdvance 4) LFinishTag Refl _ Refl
    (InstalledStep (ORemove 5) ORemoveTag Refl _ Refl
    (InstalledStep (OInsert 6 Root providerComponent) OInsertTag Refl _ Refl
    (InstalledStep (ORetire 6) ORetireTag Refl _ Refl
    (InstalledStep (ORemove 6) ORemoveTag Refl _ Refl
    (InstalledEnd Refl))))))))
  (ActorWithForcedRoots (licensedTrace r213PairLeftCore) (fst r213PairLeftGrammar) (licensedTrace r213PairLeftTail) (snd r213PairLeftGrammar))
  (MoreTransitions (Fired (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (LBegin 0) LBeginTag Refl) (licensedTrace r213PairRightCore))
  (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    NoLifecycleByEnd))
  (NoLifecycleByStep _ _ (\life, same => case same of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life, same => case same of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible) NoLifecycleByEnd))))) Refl Refl

||| The selected block owns the native opening, the physical core-plus-tail,
||| installedness to its end, and all outside-lifecycle exclusions.
public export
0 r213LeftOnlyRightBlock : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 0 (licensedTrace r213LeftOnlyPlan)
r213LeftOnlyRightBlock = MkLocatedOpenEpisodeBlock (r213PairCut 10) (r213PairCut 11) (r213PairCut 15)
  (appendTransitions (licensedTrace r213PairPrefix) (MoreTransitions (Fired (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (LBegin 4) LBeginTag Refl) (appendTransitions (licensedTrace r213PairLeftCore) (licensedTrace r213PairLeftTail)))) (MkBeginStep Refl) (licensedTrace r213PairRightCore)
  (InstalledStep (OInsert 1 (ChildOf 0) providerComponent) OInsertTag Refl _ Refl
    (InstalledStep (ORetire 1) ORetireTag Refl _ Refl
    (InstalledStep (LAdvance 0) LFinishTag Refl _ Refl
    (InstalledStep (ORemove 1) ORemoveTag Refl _ Refl
    (InstalledEnd Refl)))))
  (ActorWithoutForcedRoots (licensedTrace r213PairRightCore) (fst r213PairRightGrammar))
  NoTransitions
  (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life, same => case same of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life, same => case same of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    NoLifecycleByEnd))))))))))
  NoLifecycleByEnd Refl Refl

||| Native per-edge labels indexed by the same constructor spine. These
||| transport to the local observation surface without matching on a fixed
||| dependent occurrence against multiple closed positions.
public export
data NativeLabelSpine :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (label : Action name key value world error -> RuleTag -> Type) ->
  {first, last : SystemState name key value world error} -> Transitions first last -> Type where
  NativeLabelsEnd : {name, key, world, error : Type} -> {value : key -> Type} ->
    {label : Action name key value world error -> RuleTag -> Type} ->
    {state : SystemState name key value world error} -> NativeLabelSpine label (NoTransitions {state})
  NativeLabelsStep : {name, key, world, error : Type} -> {value : key -> Type} ->
    {label : Action name key value world error -> RuleTag -> Type} ->
    {first, middle, last : SystemState name key value world error} ->
    (head : Transition first middle) -> (rest : Transitions middle last) ->
    (0 observed : label (transitionAction head) (transitionTag head)) -> NativeLabelSpine label rest ->
    NativeLabelSpine label (MoreTransitions head rest)

public export
0 nativeLabelsToLocal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  (label : Action name key value world error -> RuleTag -> Type) ->
  NativeLabelSpine label trace -> O19LocalLabels label trace
nativeLabelsToLocal label labels = o19OneSidedNativeLabels label (\edge, occurs => walk labels edge occurs)
  where
    0 walk : {before, afterState, start, end : SystemState name key value world error} ->
      {line : Transitions start end} -> NativeLabelSpine label line ->
      (edge : Transition before afterState) -> OccursIn edge line -> label (transitionAction edge) (transitionTag edge)
    walk (NativeLabelsStep head rest observed tail) _ OccursHere = observed
    walk (NativeLabelsStep head rest observed tail) edge (OccursLater later) = walk tail edge later

||| True local right-core labels of this source. In each Retire/Remove the
||| controlled name is really the right actor's child, not the selected left.
public export
0 r213RightCoreNativeLabels : O19LocalLabels (O19ExpandedRightLabel 4 0) (blockBody r213LeftOnlyRightBlock)
r213RightCoreNativeLabels = nativeLabelsToLocal (O19ExpandedRightLabel 4 0)
  (NativeLabelsStep _ _ (ExpandedChildLabel 1 providerComponent (\same => case same of Refl impossible))
  (NativeLabelsStep _ _ (ExpandedControlLabel 1 LocalRetire (\same => case same of Refl impossible))
  (NativeLabelsStep _ _ (ExpandedPaperLabel OwnedFinishLabel)
  (NativeLabelsStep _ _ (ExpandedControlLabel 1 LocalRemove (\same => case same of Refl impossible)) NativeLabelsEnd))))

||| Reuse the R209 control cell's producer on the original (pre-passage)
||| ORemove, obtaining its actual source fiber without assuming a lookup.
public export
0 r213OriginalLeftRemoveFiber : (fiber : Fiber Nat ToyKey ToyValue ToyRuntime String **
  lookupFiber @{the (DecEq Nat) %search} 6 (registry (r213PairCut 9)) = Just fiber)
r213OriginalLeftRemoveFiber = o19AlignedControlSourceFiber
  (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 6
  (Fired {before = r213PairCut 9} {afterState = r213PairCut 10} (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    (ORemove 6) ORemoveTag Refl)
  (AlignedStep (ORemove 6) ORemoveTag Refl NoTransitions AlignedEnd) LocalRemove Refl
