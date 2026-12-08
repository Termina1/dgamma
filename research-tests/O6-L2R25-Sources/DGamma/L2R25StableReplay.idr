module DGamma.L2R25StableReplay

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5Extensional
import DGamma.L2R5ExtensionalRetire
import DGamma.L2R6ForcedScan
import DGamma.L2R6Iteration
import DGamma.L2R10PhaseScan
import DGamma.L2R18NativePassage
import DGamma.L2R20RetireSquare
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R23ChainWord
import DGamma.L2R23GroupPassage
import DGamma.L2R23TailReplay
import DGamma.L2R25StableSchedule
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Uses a source-owned actual child lookup, independent of the current
||| root choice. A copied delay is still internal for this reason alone.
export
0 stableDelayInternal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} ->
  {source, end : SystemState name key value world error} ->
  (step : StableDelay name key world error value ne ke owner eligible source end) ->
  RootOrchestrationStep ne (delayEdge step) -> Void
stableDelayInternal {ne} {owner} {source} step external =
  case trans (sym (rootInputHasNoPhaseOwner ne (delayEdge step) external))
    (rewrite childLookup step in cong phaseParentOwner (childOwned step)) of
    Refl impossible

||| The value is the rebuilt grammar, not a proof that a separate replayer
||| returned this trace. The birth count and exact copied word are retained.
public export
record StableReplay (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (owner : name) (eligible : name -> Type)
  {initial, boundary, oldFirst, oldEnd, current : SystemState name key value world error}
  {history : Transitions initial boundary}
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history)
  (n : Nat) {original : Transitions oldFirst oldEnd}
  (0 sourceRun : StableSchedule ne ke owner eligible base n original) where
  constructor MkStableReplay
  copiedEnd : SystemState name key value world error
  copiedTrace : Transitions current copiedEnd
  copiedStable : StableSchedule ne ke owner eligible base n copiedTrace
  0 copiedWord : chainWord original = chainWord copiedTrace
  0 copiedExternal : SameExternalOrchestration ne original copiedTrace
  0 copiedEndpoint : RegistryExtensional name key world error value ne oldEnd copiedEnd
  0 copiedStableSum : stableDelaySum sourceRun = stableDelaySum copiedStable

||| Rebuild a literal Retire across equal live bindings. Same label, actual
||| target, actual lookup, and the original source-only classification.
public export
0 copyDelayWitness : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} ->
  {oldFirst, oldLast, newFirst, newLast : SystemState name key value world error} ->
  (edge : StableDelay name key world error value ne ke owner eligible oldFirst oldLast) ->
  (0 same : RegistryExtensional name key world error value ne oldFirst newFirst) ->
  (0 valid : registryWellFormed @{ne} @{ke} newFirst = True) ->
  (0 checked : checkedApplyAction @{ne} @{ke} (ORetire (childName edge)) newFirst = Just (ORetireTag, newLast)) ->
  StableDelay name key world error value ne ke owner eligible newFirst newLast
copyDelayWitness edge same valid checked = MkStableDelay (childName edge) (childBefore edge) (childEligible edge)
  (trans (sym (extensionalLookup same (childName edge))) (childLookup edge)) (childOwned edge) valid checked

||| Replay the remaining checked word, including independently delayed
||| roots and a final arbitrary retire suffix. Root guards are RE-derived
||| from actual unique entries by the R23 replay kernel, not copied blindly.
export
0 replayStableSchedule : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {owner : name} -> {eligible : name -> Type} -> {n : Nat} ->
  {initial, boundary, oldFirst, oldEnd : SystemState name key value world error} ->
  {history : Transitions initial boundary} -> {source : Transitions oldFirst oldEnd} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
  (current : SystemState name key value world error) -> (sourceRun : StableSchedule ne ke owner eligible base n source) ->
  (0 same : RegistryExtensional name key world error value ne oldFirst current) ->
  (0 valid : registryWellFormed @{ne} @{ke} current = True) ->
  StableReplay name key world error value ne ke owner eligible {current} base n sourceRun
replayStableSchedule ne ke current (StableEnd state) same valid =
  MkStableReplay current NoTransitions (StableEnd current) Refl SameExternalOrchestrationEnd same Refl
replayStableSchedule {name} {key} {world} {error} {value} {owner} {eligible} {base} ne ke current
  (StableWait {n} {first} {mid} {rest} edge later) same valid =
  case checkedRetireAcrossExtensional ne ke (childName edge) first mid current ORetireTag (delayChecked edge) same valid of
    MkCheckedExtensionalStep newMid checked nextSame =>
      finish newMid (copyDelayWitness edge same valid checked) Refl
        (replayStableSchedule ne ke newMid later nextSame
          (checkedActionTargetValid ne ke (ORetire (childName edge)) current newMid ORetireTag checked))
  where
    0 finish : (newMid : SystemState name key value world error) ->
      (newEdge : StableDelay name key world error value ne ke owner eligible current newMid) ->
      (0 sameChild : childName edge = childName newEdge) ->
      StableReplay name key world error value ne ke owner eligible {current = newMid} base n later ->
      StableReplay name key world error value ne ke owner eligible {current} base n (StableWait edge later)
    finish newMid newEdge sameChild (MkStableReplay last copy copied word external endpoint measure) =
      MkStableReplay last (MoreTransitions (delayEdge newEdge) copy) (StableWait newEdge copied)
        (trans (cong (ORetire (childName edge) ::) word) (cong (\c => ORetire c :: chainWord copy) sameChild))
        (SkipLeftInternal (delayEdge edge) rest (stableDelayInternal edge)
          (SkipRightInternal (delayEdge newEdge) copy (stableDelayInternal newEdge) external)) endpoint (trans (waitSum edge later) (trans (cong (n +) measure) (sym (waitSum newEdge copied))))
replayStableSchedule {name} {key} {world} {error} {value} {owner} {eligible} {base} ne ke current
  (StableBirth {n} {first} {mid} {rest} root comp checked noRelease foreign separate later) same valid =
  case replayRootBirth ne ke root comp first mid current checked same valid of
    MkCheckedExtensionalStep born copyCheck nextSame => finish born copyCheck
      (replayStableSchedule ne ke born later nextSame
        (checkedActionTargetValid ne ke (OInsert root Root comp) current born OInsertTag copyCheck))
  where
    0 finish : (born : SystemState name key value world error) ->
      (0 copyCheck : checkedApplyAction @{ne} @{ke} (OInsert root Root comp) current = Just (OInsertTag, born)) ->
      StableReplay name key world error value ne ke owner eligible {current = born} base n later ->
      StableReplay name key world error value ne ke owner eligible {current} base (S n)
        (StableBirth {first} {mid} root comp checked noRelease foreign separate later)
    finish born copyCheck (MkStableReplay last copy copied word external endpoint measure) =
      MkStableReplay last (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag copyCheck) copy)
        (StableBirth root comp copyCheck noRelease foreign separate copied)
        (cong (OInsert root Root comp ::) word)
        (MatchExternalInput (OInsert root Root comp) (Fired ne ke (OInsert root Root comp) OInsertTag checked) rest (RootInsertStep Refl)
          (Fired ne ke (OInsert root Root comp) OInsertTag copyCheck) copy (RootInsertStep Refl) Refl Refl external) endpoint (trans (birthSum {first} {mid} root comp checked noRelease foreign separate later)
          (trans measure (sym (birthSum {first = current} {mid = born} root comp copyCheck noRelease foreign separate copied))))
