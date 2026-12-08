module DGamma.L2R24CursorCuts

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R4OrdinalObservation
import DGamma.L2R5RootCatalog
import DGamma.L2R5Extensional
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Iteration
import DGamma.L2R18NativePassage
import DGamma.L2R18ReleaseInterval
import DGamma.L2R20RetireNormalize
import DGamma.L2R20RetireSquare
import DGamma.L2R20RetireSpine
import DGamma.L2R20RetireScans
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R23MeasuredReach
import DGamma.L2R23TwoDelay
import DGamma.L2R23TwoDelayMeasure
import DGamma.L2R23TwoDelayPhases
import DGamma.L2R24AdmittedCuts
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Physical root insertion at an independently checked cursor's birth cut.
public export
record CursorBirth (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (root : name) (comp : Component key value world error)
  {initial, final : SystemState name key value world error} (whole : Transitions initial final) (slot : Nat) where
  constructor MkCursorBirth
  birthSource, birthTarget : SystemState name key value world error
  priorBirth : Transitions initial birthSource
  afterBirth : Transitions birthTarget final
  0 nativeBirth : checkedApplyAction @{ne} @{ke} (OInsert root Root comp) birthSource = Just (OInsertTag, birthTarget)
  0 birthSplit : appendTransitions priorBirth (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag nativeBirth) afterBirth) = whole
  0 birthSlot : transitionCount priorBirth = slot

||| The actual last child Retire of a nonempty gap, and the checked old
||| root insertion immediately after it, including source lookup/owner.
public export
record CursorCross (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (root, owner : name) (comp : Component key value world error)
  {initial, final : SystemState name key value world error} (whole : Transitions initial final) (slot : Nat) where
  constructor MkCursorCross
  retireSource, originalCut, originalBorn : SystemState name key value world error
  priorCross : Transitions initial retireSource
  originalRetire : ForeignRetire name key world error value ne ke root owner retireSource originalCut
  afterPair : Transitions originalBorn final
  0 originalBirth : checkedApplyAction @{ne} @{ke} (OInsert root Root comp) originalCut = Just (OInsertTag, originalBorn)
  0 crossSplit : appendTransitions priorCross (MoreTransitions (foreignRetireEdge originalRetire)
    (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag originalBirth) afterPair)) = whole
  0 crossSlot : transitionCount priorCross = slot

||| Second birth of the actual native cursor, counting only preceding
||| physical edges in its first delay.
export
0 secondCursorBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {second, third, owner : name} ->
  {secondComp, thirdComp : Component key value world error} -> {p, q, r : Nat} ->
  {first : SystemState name key value world error} ->
  (run : TwoBirthRun name key world error value ne ke second third owner secondComp thirdComp p q r first) ->
  CursorBirth name key world error value ne ke second secondComp (twoRunTrace run) p
secondCursorBirth {ne} {ke} {third} {secondComp} {thirdComp} run =
  MkCursorBirth (beforeSecond run) (afterSecond run) (beforeSecondTrace run)
    (appendTransitions (beforeThirdTrace run) (MoreTransitions (Fired ne ke (OInsert third Root thirdComp) OInsertTag (thirdCheck run))
      (afterThirdTrace run))) (secondCheck run) Refl (fst (chainRetireGap secondComp 0 (beforeSecondRun run)))

||| Third birth of the actual native cursor, counting the second birth and
||| both live preceding gaps on this exact trace.
export
0 thirdCursorBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {second, third, owner : name} ->
  {secondComp, thirdComp : Component key value world error} -> {p, q, r : Nat} ->
  {first : SystemState name key value world error} ->
  (run : TwoBirthRun name key world error value ne ke second third owner secondComp thirdComp p q r first) ->
  CursorBirth name key world error value ne ke third thirdComp (twoRunTrace run) (p + S q)
thirdCursorBirth {name} {key} {world} {error} {value} {ne} {ke} {second} {third} {secondComp} {thirdComp} {p} {q} {first} run =
  MkCursorBirth (beforeThird run) (afterThird run) pre (afterThirdTrace run) (thirdCheck run) split count
  where
    0 e2 : Transition (beforeSecond run) (afterSecond run)
    e2 = Fired ne ke (OInsert second Root secondComp) OInsertTag (secondCheck run)
    0 e3 : Transition (beforeThird run) (afterThird run)
    e3 = Fired ne ke (OInsert third Root thirdComp) OInsertTag (thirdCheck run)
    0 pre : Transitions first (beforeThird run)
    pre = appendTransitions (beforeSecondTrace run) (MoreTransitions e2 (beforeThirdTrace run))
    0 split : appendTransitions pre (MoreTransitions e3 (afterThirdTrace run)) = twoRunTrace run
    split = appendTransitionsAssociative (beforeSecondTrace run) (MoreTransitions e2 (beforeThirdTrace run)) (MoreTransitions e3 (afterThirdTrace run))
    0 count : transitionCount pre = p + S q
    count = trans (releaseAppendCount (beforeSecondTrace run) (MoreTransitions e2 (beforeThirdTrace run)))
      (cong2 (\a,b => a + S b) (fst (chainRetireGap secondComp 0 (beforeSecondRun run))) (fst (chainRetireGap thirdComp 0 (beforeThirdRun run))))

||| The old second-root move crosses the last actual child Retire of the
||| first gap. Later births remain in the authenticated old suffix.
export
0 secondCursorCross : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {second, third, owner : name} ->
  {secondComp, thirdComp : Component key value world error} -> {p, q, r : Nat} ->
  {first : SystemState name key value world error} ->
  (run : TwoBirthRun name key world error value ne ke second third owner secondComp thirdComp (S p) q r first) ->
  CursorCross name key world error value ne ke second owner secondComp (twoRunTrace run) p
secondCursorCross {name} {key} {world} {error} {value} {ne} {ke} {second} {third} {secondComp} {thirdComp}
  (MkTwoBirthRun source2 born2 source3 born3 ending _ (RetireSnoc {cut} {pre = earlierTrace} earlier crossed) late gap _ nextCheck tail retired) =
  MkCursorCross cut source2 born2 earlierTrace crossed post late
    (sym (appendTransitionsAssociative earlierTrace (MoreTransitions (foreignRetireEdge crossed) NoTransitions)
      (MoreTransitions (Fired ne ke (OInsert second Root secondComp) OInsertTag late) post)))
    (fst (chainRetireGap secondComp 0 earlier))
  where
    0 post : Transitions born2 ending
    post = appendTransitions gap (MoreTransitions (Fired ne ke (OInsert third Root thirdComp) OInsertTag nextCheck) tail)

||| Both third-root moves cross the last actual child Retire of their
||| positive current third gap. Nothing is selected from the new schedule.
export
0 thirdCursorCross : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {second, third, owner : name} ->
  {secondComp, thirdComp : Component key value world error} -> {p, q, r : Nat} ->
  {first : SystemState name key value world error} ->
  (run : TwoBirthRun name key world error value ne ke second third owner secondComp thirdComp p (S q) r first) ->
  CursorCross name key world error value ne ke third owner thirdComp (twoRunTrace run) (p + S q)
thirdCursorCross {name} {key} {world} {error} {value} {ne} {ke} {second} {third} {secondComp} {thirdComp} {p} {q} {first}
  (MkTwoBirthRun source2 born2 source3 born3 ending pre2 gap check2 _ (RetireSnoc {cut} {pre = earlierTrace} earlier crossed) late tail retired) =
  MkCursorCross cut source3 born3 pre crossed tail late split count
  where
    0 e2 : Transition source2 born2
    e2 = Fired ne ke (OInsert second Root secondComp) OInsertTag check2
    0 e3 : Transition source3 born3
    e3 = Fired ne ke (OInsert third Root thirdComp) OInsertTag late
    0 pre : Transitions first cut
    pre = appendTransitions pre2 (MoreTransitions e2 earlierTrace)
    0 atPair : Transitions cut ending
    atPair = MoreTransitions (foreignRetireEdge crossed) (MoreTransitions e3 tail)
    0 split : appendTransitions pre atPair = appendTransitions pre2 (MoreTransitions e2
      (appendTransitions (appendTransitions earlierTrace (MoreTransitions (foreignRetireEdge crossed) NoTransitions)) (MoreTransitions e3 tail)))
    split = trans (appendTransitionsAssociative pre2 (MoreTransitions e2 earlierTrace) atPair)
      (cong (\segment => appendTransitions pre2 (MoreTransitions e2 segment))
        (sym (appendTransitionsAssociative earlierTrace (MoreTransitions (foreignRetireEdge crossed) NoTransitions) (MoreTransitions e3 tail))))
    0 count : transitionCount pre = p + S q
    count = trans (releaseAppendCount pre2 (MoreTransitions e2 earlierTrace))
      (cong2 (\a,b => a + S b) (fst (chainRetireGap secondComp 0 gap)) (fst (chainRetireGap thirdComp 0 earlier)))

||| Prefix a real common native history to a checked birth frame, keeping
||| the exact physical ordinal in the combined trace.
export
0 prefixCursorBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {root : name} -> {comp : Component key value world error} ->
  {initial, mid, last : SystemState name key value world error} -> {localRun : Transitions mid last} -> {slot : Nat} ->
  (prior : Transitions initial mid) -> CursorBirth name key world error value ne ke root comp localRun slot ->
  CursorBirth name key world error value ne ke root comp (appendTransitions prior localRun) (transitionCount prior + slot)
prefixCursorBirth {ne} {ke} {root} {comp} prior (MkCursorBirth source target pre post accepted split atSlot) =
  MkCursorBirth source target (appendTransitions prior pre) post accepted
    (trans (appendTransitionsAssociative prior pre (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag accepted) post))
      (cong (appendTransitions prior) split))
    (trans (releaseAppendCount prior pre) (cong (transitionCount prior +) atSlot))

||| Prefix the same native history to a source crossing, preserving owner,
||| real child binding, and the original checked delayed root insert.
export
0 prefixCursorCross : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {root, owner : name} -> {comp : Component key value world error} ->
  {initial, mid, last : SystemState name key value world error} -> {localRun : Transitions mid last} -> {slot : Nat} ->
  (prior : Transitions initial mid) -> CursorCross name key world error value ne ke root owner comp localRun slot ->
  CursorCross name key world error value ne ke root owner comp (appendTransitions prior localRun) (transitionCount prior + slot)
prefixCursorCross {ne} {ke} {root} {comp} prior (MkCursorCross source cut born pre retired post accepted split atSlot) =
  MkCursorCross source cut born (appendTransitions prior pre) retired post accepted
    (trans (appendTransitionsAssociative prior pre (MoreTransitions (foreignRetireEdge retired)
        (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag accepted) post)))
      (cong (appendTransitions prior) split))
    (trans (releaseAppendCount prior pre) (cong (transitionCount prior +) atSlot))

||| Derive forcedness at the actual old birth following the source Retire.
||| The catalog completeness theorem observes that real edge after the
||| literal checked prefix, not any supplied root member or target phase.
export
0 forceCrossBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {root, owner : name} -> {comp : Component key value world error} ->
  {initial, last : SystemState name key value world error} -> {trace : Transitions initial last} -> {slot : Nat} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (frame : CursorCross name key world error value ne ke root owner comp trace slot) ->
  (0 each : (entry : RootCatalogEntry name key world error value) -> (0 appears : Elem entry (scanRootCatalog 0 trail)) ->
    ForcedOnTrace ne ke trail (catalogOrdinal entry)) ->
  ForcedOnTrace ne ke trail (S (transitionCount (priorCross frame)))
forceCrossBirth {name} {key} {world} {error} {value} {ne} {ke} {root} {comp} {initial} {last} {trace} trail frame each =
  case scanRootLookupComplete 0 trail (locatedActionOrdinal occurrence) root comp (occurrenceObserved occurrence) of
    MkRootCatalogContains entry member ordinal same =>
      replace {p = ForcedOnTrace ne ke trail} (trans ordinal afterRetire) (each entry member)
  where
    0 beforeBirth : Transitions initial (originalCut frame)
    beforeBirth = appendTransitions (priorCross frame) (MoreTransitions (foreignRetireEdge (originalRetire frame)) NoTransitions)
    0 birthEdge : Transition (originalCut frame) (originalBorn frame)
    birthEdge = Fired ne ke (OInsert root Root comp) OInsertTag (originalBirth frame)
    0 occurrence : LocatedActionOccurrence (OInsert root Root comp) trace
    occurrence = MkLocatedActionOccurrence (originalCut frame) (originalBorn frame) beforeBirth birthEdge (afterPair frame) Refl
      (trans (appendTransitionsAssociative (priorCross frame) (MoreTransitions (foreignRetireEdge (originalRetire frame)) NoTransitions)
        (MoreTransitions birthEdge (afterPair frame))) (crossSplit frame))
    0 afterRetire : locatedActionOrdinal occurrence = S (transitionCount (priorCross frame))
    afterRetire = trans (releaseAppendCount (priorCross frame) (MoreTransitions (foreignRetireEdge (originalRetire frame)) NoTransitions))
      (trans (sym (plusSuccRightSucc (transitionCount (priorCross frame)) 0))
        (cong S (plusZeroRightNeutral (transitionCount (priorCross frame)))))

||| Two actual same-slot cut frames, the moving packet's native passage,
||| and producer-owned scalar equations recover the ORIGINAL move type.
export
0 admitCursorFrames : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {root, owner : name} -> {comp : Component key value world error} ->
  {initial, oldEnd, newEnd : SystemState name key value world error} ->
  {old : Transitions initial oldEnd} -> {new : Transitions initial newEnd} -> {slot : Nat} ->
  (oldTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old) ->
  (newTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new) ->
  (motion : NativeRootPassage name key world error value old new) ->
  (oldFrame : CursorCross name key world error value ne ke root owner comp old slot) ->
  (newFrame : CursorBirth name key world error value ne ke root comp new slot) ->
  (0 each : (entry : RootCatalogEntry name key world error value) -> (0 appears : Elem entry (scanRootCatalog 0 oldTrail)) ->
    ForcedOnTrace ne ke oldTrail (catalogOrdinal entry)) ->
  (remaining : Nat) -> (0 beforeLaw : totalDistance ne ke oldTrail = S remaining) ->
  (0 afterLaw : totalDistance ne ke newTrail = remaining) ->
  (0 endpoint : RegistryExtensional name key world error value ne oldEnd newEnd) ->
  AdmittedDistanceMove name key world error value ne ke oldTrail newTrail
admitCursorFrames {ne} {ke} {root} {owner} {comp} oldTrail newTrail motion oldFrame newFrame each remaining beforeLaw afterLaw endpoint =
  admitObservedRetireMotion ne ke root owner comp oldTrail newTrail motion (priorCross oldFrame) (priorBirth newFrame)
    (originalRetire oldFrame) (originalBirth oldFrame) (nativeBirth newFrame) (afterPair oldFrame) (afterBirth newFrame)
    (crossSplit oldFrame) (birthSplit newFrame) (trans (birthSlot newFrame) (sym (crossSlot oldFrame)))
    (forceCrossBirth oldTrail oldFrame each) remaining beforeLaw afterLaw endpoint
