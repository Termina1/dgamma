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
