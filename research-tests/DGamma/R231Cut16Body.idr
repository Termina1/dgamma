module DGamma.R231Cut16Body

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionBlocks
import DGamma.R227AttachedFirstSource
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The first edge of the old licensed right tail, now ending at actual cut 16.
public export
0 cut16RightFirst : Transitions (r213PairCut 15) (r213PairCut 16)
cut16RightFirst = MoreTransitions
  (Fired (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    (OInsert 2 Root providerComponent) OInsertTag Refl) NoTransitions

||| These controls remain in the physical outside suffix, not erased.
public export
0 cut16RightSuffix : Transitions (r213PairCut 16) (r213PairCut 18)
cut16RightSuffix = MoreTransitions
  (Fired {afterState = r213PairCut 17} (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    (ORetire 2) ORetireTag Refl)
  (MoreTransitions
    (Fired (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (ORemove 2) ORemoveTag Refl) NoTransitions)

||| A literal split of the old tail, including its native dictionaries and tags.
public export
0 cut16TailSplit : appendTransitions cut16RightFirst cut16RightSuffix = licensedTrace r213PairRightTail
cut16TailSplit = Refl

||| Recover the original release, rather than replacing it with a new one.
public export
0 cut16RightRelease : AttachedRelease Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
  0 (licensedTrace r213PairRightCore) providerComponent
cut16RightRelease = use (snd r213PairRightGrammar)
  where
    0 use : OrderedForcedRootBundle (the (DecEq Nat) %search) 0 (licensedTrace r213PairRightCore) []
      (licensedTrace r213PairRightTail) ->
      AttachedRelease Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
        0 (licensedTrace r213PairRightCore) providerComponent
    use (ForcedBundleInsert _ _ _ _ label reason _) = case label of Refl => firstReasonReleased reason
    use (ForcedBundleRetire _ _ _ _ prior _ _ _ _) = void (uninhabited prior)
    use (ForcedBundleRemove _ _ _ _ prior _ _ _ _) = void (uninhabited prior)

||| The grammar permits ending immediately after the forced birth, even
||| though its actual retire/remove edges are still present outside.
public export
0 cut16RightGrammar : OrderedForcedRootBundle (the (DecEq Nat) %search)
  0 (licensedTrace r213PairRightCore) [] cut16RightFirst
cut16RightGrammar = ForcedBundleInsert 2 providerComponent _ _ Refl
  (KeyReleased cut16RightRelease) ForcedBundleEnd

export
0 cut16RightInstalled : InstalledTrace Nat ToyKey ToyRuntime String ToyValue
  (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 0
  (appendTransitions (licensedTrace r213PairRightCore) cut16RightFirst)
cut16RightInstalled = InstalledStep (OInsert 1 (ChildOf 0) providerComponent) OInsertTag Refl _ Refl
  (InstalledStep (ORetire 1) ORetireTag Refl _ Refl
    (InstalledStep (LAdvance 0) LFinishTag Refl _ Refl
      (InstalledStep (ORemove 1) ORemoveTag Refl _ Refl
        (InstalledStep (OInsert 2 Root providerComponent) OInsertTag Refl _ Refl
          (InstalledEnd Refl)))))

export
0 cut16RightNoLater : NoLifecycleBy 0 cut16RightSuffix
cut16RightNoLater = NoLifecycleByStep _ _ (\life => case life of Refl impossible)
  (NoLifecycleByStep _ _ (\life => case life of Refl impossible) NoLifecycleByEnd)

||| Third nominated view of the same right episode on the same global run.
||| Its actual opening and core are unchanged; its boundary is cut 16.
public export
0 cut16RightBlock : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue
  (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 0 (licensedTrace r213PairPlan)
cut16RightBlock = MkLocatedOpenEpisodeBlock (r213PairCut 10) (r213PairCut 11) (r213PairCut 16)
  (traceBeforeBlock r213PairRightBlock) (blockOpening r213PairRightBlock)
  (appendTransitions (licensedTrace r213PairRightCore) cut16RightFirst) cut16RightInstalled
  (ActorWithForcedRoots (licensedTrace r213PairRightCore) (fst r213PairRightGrammar) cut16RightFirst cut16RightGrammar)
  cut16RightSuffix (noEarlierLifecycle r213PairRightBlock) cut16RightNoLater
  (blockActiveAtFinal r213PairRightBlock) Refl

||| At the selected right cut, actual owner 0 remains active and root 2 is
||| already installed. No claim that this intermediate registry is globally quiet.
public export
0 cut16RightBoundary :
  (transitionCount (traceBeforeBlock cut16RightBlock) = 10,
   S (transitionCount (blockBody cut16RightBlock)) = 6,
   transitionCount (traceAfterBlock cut16RightBlock) = 2,
   supportedActiveAt @{the (DecEq Nat) %search} 0 (blockEnd cut16RightBlock) = True,
   lookupFiber @{the (DecEq Nat) %search} 2 (registry (blockEnd cut16RightBlock)) =
     Just (freshFiber providerComponent Root))
cut16RightBoundary = (Refl, Refl, Refl, Refl, Refl)
