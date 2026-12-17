module DGamma.L2R23TailReplay

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.L2R5Extensional
import DGamma.L2R5ExtensionalRetire
import DGamma.L2R6ForcedScan
import DGamma.L2R6Iteration
import DGamma.L2R8NativeWords
import DGamma.L2R13InsertExtensional
import DGamma.L2R20RetireSquare
import DGamma.L2R20RetireSpine
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R23GuardFrame
import DGamma.L2R23ChainWord
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Replay the original checked root insertion at a related valid cursor.
||| Name freshness comes from lookup; scanned declaration clearance comes
||| from actual unique entries. No replay guard is part of the hypothesis.
export
0 replayRootBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root : name) ->
  (component : Component key value world error) ->
  (source, born, reached : SystemState name key value world error) ->
  (0 original : checkedApplyAction @{ne} @{ke} (OInsert root Root component) source = Just (OInsertTag, born)) ->
  (0 entry : RegistryExtensional name key world error value ne source reached) ->
  (0 valid : registryWellFormed @{ne} @{ke} reached = True) ->
  CheckedExtensionalStep name key world error value ne ke (OInsert root Root component) reached OInsertTag born
replayRootBirth {name} {key} {world} {error} {value} ne ke root component source born reached original entry valid =
  checkedRootAcrossExtensional ne ke root component source born reached OInsertTag original entry valid
    (provisionsDisjointFrom {name} {key} {world} {error} {value} @{ke} (componentProvisions component) (bindings (registry source)))
    Refl (sym (provisionGuardExtensional ne ke (componentProvisions component) source reached entry))

||| Replay certificate over the actual native source spine. The copy keeps
||| the exact delayed-birth shape; its equations concern operations and
||| observations, not equality of checked-edge witnesses or binding lists.
public export
record ReplayedGroupTail (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (owner : name)
  {initial, boundary, oldFirst, oldEnd, current : SystemState name key value world error}
  {pre : Transitions initial boundary} {original : Transitions oldFirst oldEnd}
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre}
  (0 sourceRun : OrderedGroupTail ne ke owner base original) where
  constructor MkReplayedGroupTail
  replayedGroupEnd : SystemState name key value world error
  replayedGroupTrace : Transitions current replayedGroupEnd
  replayedGroupRun : OrderedGroupTail ne ke owner base replayedGroupTrace
  0 replayedGroupWord : nativeActionWord (orderedTailTrail sourceRun) = nativeActionWord (orderedTailTrail replayedGroupRun)
  0 replayedGroupExternal : SameExternalOrchestration ne original replayedGroupTrace
  0 replayedGroupEndpoint : RegistryExtensional name key world error value ne oldEnd replayedGroupEnd
  0 replayedGroupValid : registryWellFormed @{ne} @{ke} replayedGroupEnd = True

||| An armed replay owns every copied birth and every intervening Retire.
||| Its label equation is on the actual indexed transitions. This avoids
||| requiring reduction of an independently supplied availability reifier.
public export
record NativeGroupReplay (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (owner : name)
  {initial, boundary, oldFirst, oldEnd, current : SystemState name key value world error}
  {pre : Transitions initial boundary} (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre)
  (0 original : Transitions oldFirst oldEnd) where
  constructor MkNativeGroupReplay
  copiedGroupEnd : SystemState name key value world error
  copiedGroupTrace : Transitions current copiedGroupEnd
  copiedGroupRun : OrderedGroupTail ne ke owner base copiedGroupTrace
  0 copiedGroupWord : chainWord original = chainWord copiedGroupTrace
  0 copiedGroupExternal : SameExternalOrchestration ne original copiedGroupTrace
  0 copiedGroupEndpoint : RegistryExtensional name key world error value ne oldEnd copiedGroupEnd
  0 copiedGroupValid : registryWellFormed @{ne} @{ke} copiedGroupEnd = True

||| Root names, literal source components, and native delay counts of the
||| actual structural group. Registry data and checked witnesses are separate.
public export
0 groupLayout : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} ->
  {initial, boundary, first, last : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {trace : Transitions first last} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre} ->
  OrderedGroupTail ne ke owner base trace -> List (name, Component key value world error, Nat)
groupLayout (OrderedTailDone state) = []
groupLayout (OrderedTailBirth {n} root component delay checked noRelease more) = (root, component, n) :: groupLayout more

||| Replay the remaining authentic group. Every checked state comes from the
||| original edge and the carried lookup relation, never from a target oracle.
export
0 replayNativeGroup : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {owner : name} ->
  {initial, boundary, oldFirst, oldEnd : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {original : Transitions oldFirst oldEnd} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre} ->
  (current : SystemState name key value world error) ->
  (sourceRun : OrderedGroupTail ne ke owner base original) ->
  (0 same : RegistryExtensional name key world error value ne oldFirst current) ->
  (0 valid : registryWellFormed @{ne} @{ke} current = True) ->
  NativeGroupReplay name key world error value ne ke owner {current} base original
replayNativeGroup ne ke current (OrderedTailDone old) same valid =
  MkNativeGroupReplay current NoTransitions (OrderedTailDone current) Refl SameExternalOrchestrationEnd same valid
replayNativeGroup {name} {key} {world} {error} {value} {owner} {base} ne ke current
  (OrderedTailBirth {n} {cut} {born} {prefixRun} {rest} root comp delay sourceCheck noOwnRelease more) same valid =
  case replayRetireSpine ne ke current delay same valid of
    MkReplayedRetireSpine newCut copyTrace copied word sameCut goodCut =>
      case replayRootBirth ne ke root comp cut born newCut sourceCheck sameCut goodCut of
        MkCheckedExtensionalStep newBorn checked sameBorn =>
          case replayNativeGroup ne ke newBorn more sameBorn
            (checkedActionTargetValid ne ke (OInsert root Root comp) newCut newBorn OInsertTag checked) of
            MkNativeGroupReplay newEnd nextTrace nextRun nextWord nextExternal finalSame finalValid =>
              MkNativeGroupReplay newEnd (appendTransitions copyTrace
                (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag checked) nextTrace))
                (OrderedTailBirth {base} root comp copied checked noOwnRelease nextRun)
                (pairedWord newCut newBorn copyTrace copied word checked nextTrace nextWord)
                (sameExternalAppendSpike ne
                  (ownedSuffixesExternal ne owner (retireSpineTrail delay) (retireSpineTrail copied)
                    (retireSpineOwned delay) (retireSpineOwned copied))
                  (MatchExternalInput (OInsert root Root comp)
                    (Fired ne ke (OInsert root Root comp) OInsertTag sourceCheck) rest (RootInsertStep Refl)
                    (Fired ne ke (OInsert root Root comp) OInsertTag checked) nextTrace (RootInsertStep Refl)
                    Refl Refl nextExternal))
                finalSame finalValid
  where
    0 pairedWord : (newCut, newBorn : SystemState name key value world error) ->
      {newEnd : SystemState name key value world error} ->
      (newDelayTrace : Transitions current newCut) -> (copied : RetireSpine ne ke root owner n newDelayTrace) ->
      (0 word : nativeActionWord (retireSpineTrail delay) = nativeActionWord (retireSpineTrail copied)) ->
      (0 checked : checkedApplyAction @{ne} @{ke} (OInsert root Root comp) newCut = Just (OInsertTag, newBorn)) ->
      (newRest : Transitions newBorn newEnd) ->
      (0 nextWord : chainWord rest = chainWord newRest) ->
      chainWord (appendTransitions prefixRun (MoreTransitions
        (Fired {before = cut} {afterState = born} ne ke (OInsert root Root comp) OInsertTag sourceCheck) rest)) =
      chainWord (appendTransitions newDelayTrace (MoreTransitions
        (Fired {before = newCut} {afterState = newBorn} ne ke (OInsert root Root comp) OInsertTag checked) newRest))
    pairedWord newCut newBorn newDelayTrace copied word checked newRest nextWord =
      trans (chainWordAppend prefixRun (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag sourceCheck) rest))
        (trans (cong (\actions => actions ++ (OInsert root Root comp :: chainWord rest))
          (trans (sym (trailChainWord (retireSpineTrail delay))) (trans word (trailChainWord (retireSpineTrail copied)))))
          (trans (cong (\actions => chainWord newDelayTrace ++ (OInsert root Root comp :: actions)) nextWord)
            (sym (chainWordAppend newDelayTrace (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag checked) newRest)))))
