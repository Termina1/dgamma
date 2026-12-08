module DGamma.L2R25StablePlacement

import Builtin
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R3Attached
import DGamma.L2R3AttachedGap
import DGamma.L2R5Extensional
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R7PlacedCoverage
import DGamma.L2R20RetireScans
import DGamma.L2R21Episode
import DGamma.L2R21Grammar
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R23SelectedPhase
import DGamma.L2R23ChainWord
import DGamma.L2R23GroupRanks
import DGamma.L2R24CompactPlacement
import DGamma.L2R25StableSchedule
import DGamma.L2R25StableMotion
import DGamma.L2R25StableCompact
import DGamma.L2R25StablePhase
import Data.Bool
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The compact suffix is genuinely internal. A zero birth index alone
||| is not a guard oracle: the remaining indexed constructor is Retire.
export
0 noLifecycleInStableDelays : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} ->
  {initial, boundary, first, last : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
  {trace : Transitions first last} -> StableSchedule ne ke owner eligible base 0 trace -> NoLifecycleBy owner trace
noLifecycleInStableDelays (StableEnd state) = NoLifecycleByEnd
noLifecycleInStableDelays (StableWait {rest} edge later) = NoLifecycleByStep (delayEdge edge) rest
  (\isLife => absurd (the (False = True) isLife)) (noLifecycleInStableDelays later)

export
0 noCatalogInStableDelays : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} ->
  {initial, boundary, first, last : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
  {trace : Transitions first last} -> (run : StableSchedule ne ke owner eligible base 0 trace) ->
  (offset : Nat) -> scanRootCatalog offset (observedGroupTrail (observeStableSchedule run)) = []
noCatalogInStableDelays {name} {key} {world} {error} {value} {ne} {ke} {owner} {eligible} {initial} {boundary} {history} {base} {trace} run offset =
  trans (catalogFromNativeLabels offset (observedGroupTrail (observeStableSchedule run)))
    (trans (cong (labelCatalog offset) (trailChainWord (observedGroupTrail (observeStableSchedule run)))) (none run offset))
  where
    0 none : {start, end : SystemState name key value world error} -> {tail : Transitions start end} ->
      StableSchedule ne ke owner eligible base 0 tail -> (slot : Nat) -> labelCatalog slot (chainWord tail) = []
    none (StableEnd state) slot = Refl
    none (StableWait edge later) slot = none later (S slot)

||| Birth-only slice of this exact compact native output. The coverage field
||| compares catalogs of its literal full tail and literal sliced births.
||| No independently computed reference bundle enters the telescope.
public export
record CompactBirthSlice (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (owner : name) (eligible : name -> Type)
  {initial, boundary, coreStart, coreEnd, first, last : SystemState name key value world error}
  {history : Transitions initial boundary}
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history)
  (core : Transitions coreStart coreEnd) (already : List name) (n : Nat)
  {trace : Transitions first last} (source : StableSchedule ne ke owner eligible base n trace) where
  constructor MkCompactBirthSlice
  sliceCut : SystemState name key value world error
  sliceBirths : Transitions first sliceCut
  sliceAfter : Transitions sliceCut last
  0 sliceSplit : appendTransitions sliceBirths sliceAfter = trace
  0 sliceOrdered : DGamma.L2R3Attached.OrderedForcedRootBundle ne owner core already sliceBirths
  0 sliceInstalled : InstalledTrace name key world error value ne ke owner sliceBirths
  0 sliceSilent : NoLifecycleBy owner sliceAfter
  sliceTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value sliceBirths
  0 sliceWidth : transitionCount sliceBirths = n
  0 sliceCatalog : (offset : Nat) -> scanRootCatalog offset (observedGroupTrail (observeStableSchedule source)) = scanRootCatalog offset sliceTrail

||| Two native reifiers of a chain read the same catalog; the proof is
||| through actual action labels, never equality of availability proofs.
export
0 catalogOnStableChain : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  (start : Nat) -> (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  scanRootCatalog start trail = labelCatalog start (chainWord trace)
catalogOnStableChain start trail = trans (catalogFromNativeLabels start trail) (cong (labelCatalog start) (trailChainWord trail))

||| Take exactly the contiguous birth prefix. Every later attachment uses
||| the immediately preceding ACTUAL birth; the final tail is left intact.
export
0 sliceCompactBirths : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner, prior : name} -> {eligible : name -> Type} -> {older : List name} ->
  {initial, boundary, coreStart, coreEnd, first, last : SystemState name key value world error} ->
  {history : Transitions initial boundary} -> {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
  (core : Transitions coreStart coreEnd) -> {n : Nat} -> {trace : Transitions first last} ->
  {source : StableSchedule ne ke owner eligible base n trace} ->
  (0 active : installedAt @{ne} owner first = True) -> CompactStable source ->
  CompactBirthSlice name key world error value ne ke owner eligible base core (prior :: older) n source
sliceCompactBirths {first} {trace} core active (CompactDelayTail tail) =
  MkCompactBirthSlice first NoTransitions trace Refl DGamma.L2R3Attached.ForcedBundleEnd (InstalledEnd active)
    (noLifecycleInStableDelays tail) (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd first) Refl (noCatalogInStableDelays tail)
sliceCompactBirths {name} {key} {world} {error} {value} {ne} {ke} {owner} {prior} {older} {base} {first} {last}
  core active (CompactKeepBirth {eligible} {n} {mid} {rest} root comp checked noRelease foreign separate tail compact) =
  build (sliceCompactBirths {prior = root} {older = prior :: older} core stillInstalled compact)
  where
    0 stillInstalled : installedAt @{ne} owner mid = True
    stillInstalled = installedAfterNonLife ne ke owner (OInsert root Root comp) OInsertTag first mid Refl checked active
    0 birth : Transition first mid
    birth = Fired ne ke (OInsert root Root comp) OInsertTag checked
    0 source : StableSchedule ne ke owner eligible base (S n) (MoreTransitions birth rest)
    source = StableBirth {first} {mid} root comp checked noRelease foreign separate tail
    0 build : CompactBirthSlice name key world error value ne ke owner eligible base core (root :: prior :: older) n tail ->
      CompactBirthSlice name key world error value ne ke owner eligible base core (prior :: older) (S n) source
    build (MkCompactBirthSlice cut births afterRun split order installed silent trail width covers) =
      MkCompactBirthSlice cut (MoreTransitions birth births) afterRun (cong (MoreTransitions birth) split)
        (DGamma.L2R3Attached.ForcedBundleStep root comp birth births Refl (DGamma.L2R3Attached.EarlierForcedRoot {earlier = prior} Here) order)
        (InstalledStep (OInsert root Root comp) OInsertTag checked births active installed) silent
        (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep first birth births trail) (cong S width)
        (\offset => trans (catalogOnStableChain offset (observedGroupTrail (observeStableSchedule source)))
          (cong (MkRootCatalogEntry offset root comp ::)
            (trans (sym (catalogOnStableChain (S offset) (observedGroupTrail (observeStableSchedule tail)))) (covers (S offset)))))
