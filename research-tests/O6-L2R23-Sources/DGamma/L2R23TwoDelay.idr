module DGamma.L2R23TwoDelay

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
import DGamma.L2R10PhaseScan
import DGamma.L2R18NativePassage
import DGamma.L2R20RetireSquare
import DGamma.L2R20RetireSpine
import DGamma.L2R20RetireProgress
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R23ChainWord
import DGamma.L2R23TailReplay
import DGamma.L2R23GroupPassage
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Re-index a real (possibly just replayed) child Retire for the next root
||| in the same group. Only the name disjointness indices change.
export
0 retireForLaterRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {beforeRoot, afterRoot, owner : name} ->
  {source, end : SystemState name key value world error} ->
  (step : ForeignRetire name key world error value ne ke beforeRoot owner source end) ->
  (0 foreign : Not (owner = afterRoot)) -> (0 other : Not (retiredChild step = afterRoot)) ->
  ForeignRetire name key world error value ne ke afterRoot owner source end
retireForLaterRoot (MkForeignRetire child payload found parent oldForeign oldOther valid checked) foreign other =
  MkForeignRetire child payload found parent foreign other valid checked

||| Two later native births after an immutable seed cut. All three native
||| child-Retire runs are physically counted, and the final one is not a
||| delay of any birth. Names/components are fixed across a motion.
public export
record TwoBirthRun (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (second, third, owner : name)
  (secondComp, thirdComp : Component key value world error)
  (beforeCount, betweenCount, afterCount : Nat) (first : SystemState name key value world error) where
  constructor MkTwoBirthRun
  beforeSecond, afterSecond, beforeThird, afterThird, runEnd : SystemState name key value world error
  beforeSecondTrace : Transitions first beforeSecond
  beforeSecondRun : RetireSpine ne ke second owner beforeCount beforeSecondTrace
  0 secondCheck : checkedApplyAction @{ne} @{ke} (OInsert second Root secondComp) beforeSecond = Just (OInsertTag, afterSecond)
  beforeThirdTrace : Transitions afterSecond beforeThird
  beforeThirdRun : RetireSpine ne ke third owner betweenCount beforeThirdTrace
  0 thirdCheck : checkedApplyAction @{ne} @{ke} (OInsert third Root thirdComp) beforeThird = Just (OInsertTag, afterThird)
  afterThirdTrace : Transitions afterThird runEnd
  afterThirdRun : RetireSpine ne ke third owner afterCount afterThirdTrace

||| Physical word of the cursor; the actual checked states and not the gap
||| counts determine its Transition values.
public export
0 twoRunTrace : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {second, third, owner : name} ->
  {secondComp, thirdComp : Component key value world error} -> {p, q, r : Nat} ->
  {first : SystemState name key value world error} ->
  (run : TwoBirthRun name key world error value ne ke second third owner secondComp thirdComp p q r first) ->
  Transitions first (runEnd run)
twoRunTrace {ne} {ke} {second} {third} {secondComp} {thirdComp} run =
  appendTransitions (beforeSecondTrace run) (MoreTransitions
    (Fired ne ke (OInsert second Root secondComp) OInsertTag (secondCheck run))
    (appendTransitions (beforeThirdTrace run) (MoreTransitions
      (Fired ne ke (OInsert third Root thirdComp) OInsertTag (thirdCheck run)) (afterThirdTrace run))))

||| Reify the checked finite cursor alongside its full release and catalog
||| facts. The already-retargeted terminal Retires cannot add roots.
export
0 twoRunObservation : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {second, third, owner : name} ->
  {secondComp, thirdComp : Component key value world error} -> {p, q, r : Nat} ->
  {initial, boundary, first : SystemState name key value world error} ->
  {pre : Transitions initial boundary} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (0 skipSecond : (b : Nat) -> scanReleaseOrdinals ne ke secondComp 0 b base = []) ->
  (0 skipThird : (b : Nat) -> scanReleaseOrdinals ne ke thirdComp 0 b base = []) ->
  (run : TwoBirthRun name key world error value ne ke second third owner secondComp thirdComp p q r first) ->
  ObservedGroupTail name key world error value ne ke base (twoRunTrace run)
twoRunObservation {ne} {ke} {second} {third} {owner} {secondComp} {thirdComp} base skipSecond skipThird run =
  observeDelayedBirth {nameEq = ne} {keyEq = ke} {root = second} {owner} {base} secondComp
    (beforeSecondRun run) (secondCheck run) skipSecond
    (observeDelayedBirth {nameEq = ne} {keyEq = ke} {root = third} {owner} {base} thirdComp
      (beforeThirdRun run) (thirdCheck run) skipThird (observeRetirementAfterGroup (afterThirdRun run)))

||| The re-indexed retirement is the SAME operation and checked edge,
||| not a new edit of the schedule. The changed proofs are not compared.
export
0 retireReindexEdge : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {beforeRoot, afterRoot, owner : name} ->
  {source, end : SystemState name key value world error} ->
  (step : ForeignRetire name key world error value ne ke beforeRoot owner source end) ->
  (0 foreign : Not (owner = afterRoot)) -> (0 other : Not (retiredChild step = afterRoot)) ->
  foreignRetireEdge (retireForLaterRoot step foreign other) = foreignRetireEdge step
retireReindexEdge (MkForeignRetire child payload found parent oldForeign oldOther valid checked) foreign other = Refl

||| The next cursor and this motion share one actual terminal; there is no
||| pure-function comparison and no external schedule or end-state premise.
public export
record TwoRunStep (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (second, third, owner : name)
  (secondComp, thirdComp : Component key value world error) (p, q, r : Nat)
  {initial, first, oldEnd : SystemState name key value world error}
  (pre : Transitions initial first) (original : Transitions initial oldEnd) where
  constructor MkTwoRunStep
  nextRun : TwoBirthRun name key world error value ne ke second third owner secondComp thirdComp p q r first
  0 nextPassage : NativeRootPassage name key world error value original (appendTransitions pre (twoRunTrace nextRun))
  0 nextExternal : SameExternalOrchestration ne original (appendTransitions pre (twoRunTrace nextRun))
  0 nextEndpoint : RegistryExtensional name key world error value ne oldEnd (runEnd nextRun)

||| Specialized view of replay across an as-yet-unmoved last root. This
||| retains the actual copied preceding/succeeding Retire runs, including
||| the checked root and extensional result used by the NEXT movement.
public export
record LastBirthReplay (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (root, owner : name)
  (comp : Component key value world error) (q, r : Nat)
  {oldFirst, oldCut, oldBorn, oldEnd, current : SystemState name key value world error}
  (before : Transitions oldFirst oldCut) (0 oldCheck : checkedApplyAction @{ne} @{ke}
    (OInsert root Root comp) oldCut = Just (OInsertTag, oldBorn)) (afterRun : Transitions oldBorn oldEnd) where
  constructor MkLastBirthReplay
  copiedLastCut, copiedLastBorn, copiedLastEnd : SystemState name key value world error
  copiedLastBefore : Transitions current copiedLastCut
  copiedLastDelay : RetireSpine ne ke root owner q copiedLastBefore
  0 copiedLastCheck : checkedApplyAction @{ne} @{ke} (OInsert root Root comp) copiedLastCut = Just (OInsertTag, copiedLastBorn)
  copiedLastAfter : Transitions copiedLastBorn copiedLastEnd
  copiedLastTrailing : RetireSpine ne ke root owner r copiedLastAfter
  0 copiedLastWord : chainWord (appendTransitions before
    (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag oldCheck) afterRun)) =
    chainWord (appendTransitions copiedLastBefore
      (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag copiedLastCheck) copiedLastAfter))
  0 copiedLastExternal : SameExternalOrchestration ne (appendTransitions before
    (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag oldCheck) afterRun))
    (appendTransitions copiedLastBefore (MoreTransitions
      (Fired ne ke (OInsert root Root comp) OInsertTag copiedLastCheck) copiedLastAfter))
  0 copiedLastEndpoint : RegistryExtensional name key world error value ne oldEnd copiedLastEnd

||| Replay the remaining delayed birth and trailing controls, pointedly
||| retaining the native gap rather than inverting a reified target word.
export
0 replayLastBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root, owner : name) -> (comp : Component key value world error) ->
  {q, r : Nat} -> {oldFirst, oldCut, oldBorn, oldEnd : SystemState name key value world error} ->
  {before : Transitions oldFirst oldCut} -> {afterTrace : Transitions oldBorn oldEnd} ->
  (current : SystemState name key value world error) ->
  (delay : RetireSpine ne ke root owner q before) ->
  (0 oldCheck : checkedApplyAction @{ne} @{ke} (OInsert root Root comp) oldCut = Just (OInsertTag, oldBorn)) ->
  (tail : RetireSpine ne ke root owner r afterTrace) ->
  (0 same : RegistryExtensional name key world error value ne oldFirst current) ->
  (0 valid : registryWellFormed @{ne} @{ke} current = True) ->
  LastBirthReplay name key world error value ne ke root owner comp q r {current} before oldCheck afterTrace
replayLastBirth ne ke root owner comp {oldCut} {oldBorn} {before} {afterTrace} current delay oldCheck tail same valid =
  case replayRetireSpine ne ke current delay same valid of
    MkReplayedRetireSpine newCut copyDelay copiedGap gapWord sameCut validCut =>
      case replayRootBirth ne ke root comp oldCut oldBorn newCut oldCheck sameCut validCut of
        MkCheckedExtensionalStep newBorn copyBirth sameBorn =>
          case replayRetireSpine ne ke newBorn tail sameBorn
            (checkedActionTargetValid ne ke (OInsert root Root comp) newCut newBorn OInsertTag copyBirth) of
            MkReplayedRetireSpine newEnd copyAfter copiedSuffix afterWord sameEnd validEnd =>
              MkLastBirthReplay newCut newBorn newEnd copyDelay copiedGap copyBirth copyAfter copiedSuffix
                (exactWords newCut newBorn copyBirth copyDelay copiedGap copyAfter copiedSuffix gapWord afterWord)
                (sameExternalAppendSpike ne
                  (ownedSuffixesExternal ne owner (retireSpineTrail delay) (retireSpineTrail copiedGap)
                    (retireSpineOwned delay) (retireSpineOwned copiedGap))
                  (MatchExternalInput (OInsert root Root comp)
                    (Fired ne ke (OInsert root Root comp) OInsertTag oldCheck) afterTrace (RootInsertStep Refl)
                    (Fired ne ke (OInsert root Root comp) OInsertTag copyBirth) copyAfter (RootInsertStep Refl) Refl Refl
                    (ownedSuffixesExternal ne owner (retireSpineTrail tail) (retireSpineTrail copiedSuffix)
                      (retireSpineOwned tail) (retireSpineOwned copiedSuffix)))) sameEnd
  where
    0 exactWords : (newCut, newBorn : SystemState name key value world error) ->
      {newEnd : SystemState name key value world error} ->
      (0 bornCheck : checkedApplyAction @{ne} @{ke} (OInsert root Root comp) newCut = Just (OInsertTag, newBorn)) ->
      (newDelay : Transitions current newCut) -> (newGap : RetireSpine ne ke root owner q newDelay) ->
      (newAfter : Transitions newBorn newEnd) -> (newTail : RetireSpine ne ke root owner r newAfter) ->
      (0 gapWord : nativeActionWord (retireSpineTrail delay) = nativeActionWord (retireSpineTrail newGap)) ->
      (0 afterWord : nativeActionWord (retireSpineTrail tail) = nativeActionWord (retireSpineTrail newTail)) ->
      chainWord (appendTransitions before
        (MoreTransitions (Fired {before = oldCut} {afterState = oldBorn} ne ke (OInsert root Root comp) OInsertTag oldCheck) afterTrace)) =
      chainWord (appendTransitions newDelay
        (MoreTransitions (Fired {before = newCut} {afterState = newBorn} ne ke (OInsert root Root comp) OInsertTag bornCheck) newAfter))
    exactWords newCut newBorn bornCheck newDelay newGap newAfter newTail gapWord afterWord =
      trans (chainWordAppend before (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag oldCheck) afterTrace))
        (trans (cong (\actions => actions ++ (OInsert root Root comp :: chainWord afterTrace))
          (trans (sym (trailChainWord (retireSpineTrail delay))) (trans gapWord (trailChainWord (retireSpineTrail newGap)))))
          (trans (cong (\actions => chainWord newDelay ++ (OInsert root Root comp :: actions))
            (trans (sym (trailChainWord (retireSpineTrail tail))) (trans afterWord (trailChainWord (retireSpineTrail newTail)))))
            (sym (chainWordAppend newDelay (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag bornCheck) newAfter)))))

||| Change only native concatenation parentheses around an already checked
||| crossing. This aligns both outputs, not just their external words.
export
0 alignNativeMotion : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {initial, oldEnd, newEnd : SystemState name key value world error} ->
  {left, left' : Transitions initial oldEnd} -> {right, right' : Transitions initial newEnd} ->
  (0 before : left = left') -> (0 afterMotion : right = right') ->
  (NativeRootPassage name key world error value left right, SameExternalOrchestration ne left right) ->
  (NativeRootPassage name key world error value left' right', SameExternalOrchestration ne left' right')
alignNativeMotion Refl Refl motion = motion
