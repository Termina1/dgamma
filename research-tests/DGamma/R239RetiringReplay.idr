module DGamma.R239RetiringReplay

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R227AttachedRootFrame
import DGamma.R230SerialRootBegin
import DGamma.R230EmptyNeighborFinish
import DGamma.R222SerialCheckedReplay
import DGamma.R222SerialReplayR214
import DGamma.R236NativeTape
import DGamma.R237SegmentedReplay
import DGamma.R237SegmentedSuccess
import DGamma.R237SegmentedIdentity
import DGamma.R237SegmentedGeometry
import DGamma.R239SourceTail
import DGamma.R239ReturnedTail
import DGamma.R239RegistryEndpoint
import DGamma.R239ActualEndpoint
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| A nonempty suffix read from one real checked original ORetire. Replay
||| again takes only original commands, not the old proof's reached tape.
public export
r239ReplayRetiringSource : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {owner : name} -> (actor, root : name) ->
  (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  (olderNext : SystemState name key value world error) ->
  (0 originalRetire : checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (ORetire root) (sourceFinished input) = Just (ORetireTag, olderNext)) ->
  Maybe (SegmentedReplay name key world error value nameEq keyEq (r239Front input)
    [LBegin actor, LAdvance actor] [OInsert root Root component] [ORetire root])
r239ReplayRetiringSource nameEq keyEq actor root component input olderNext originalRetire =
  r237ReplaySegments nameEq keyEq (MkSystemState (sourceAmbient input) (sourceRegistry input)) (r239Front input)
    [transitionAction (beginTransition (sourceOpening input)),
     transitionAction (Fired nameEq keyEq (LAdvance actor) LFinishTag (sourceFinish input))]
    [transitionAction (Fired nameEq keyEq (OInsert root Root component) OInsertTag (sourceRootChecked input))]
    [transitionAction (Fired nameEq keyEq (ORetire root) ORetireTag originalRetire)]
