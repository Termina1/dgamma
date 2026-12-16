module DGamma.CP5Def19ExactCounterexample

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5Def19NativeProvision
import DGamma.CP5Def19OwnedIterations
import DGamma.Effects
import DGamma.Metatheory
import DGamma.Section3Example
import Data.Bool

import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

ClientLocal : Type
ClientLocal = LocalState ToyKey ToyValue ToyRuntime toyEmptySpec

||| The declared input still governs the L-Begin guard. The singleton
||| callback itself ignores the supplied value and cannot raise.
public export
clientStep : StepEffect ToyKey ToyValue ToyRuntime String [ServiceA] toyEmptySpec
clientStep = MkStepEffect Nothing (\_, s => Right (s, id)) witness
  where
    0 witness : {auto eq : DecEq ToyKey} -> (cap : DepValues ToyKey ToyValue [ServiceA]) ->
      (before, after : ClientLocal) -> (undo : ClientLocal -> ClientLocal) ->
      Right {a = String} (before, Prelude.id) = Right (after, undo) ->
      normalizeLocal toyEmptySpec before = before -> undo (normalizeLocal toyEmptySpec after) = before
    witness cap before before Prelude.id Refl exact = exact

public export
client : Component ToyKey ToyValue ToyRuntime String
client = MkComponent toySpecA toyEmptySpec [clientStep]

public export
clientProgram : List (OwnedIteration (OwnedTable ToyKey ToyValue toyEmptySpec))
clientProgram = [idleStage Nothing]

public export
0 clientIsModelled : NativeProgramModel providerTick (componentProgram client) clientProgram
clientIsModelled = ModelStep (MkNativeStageModel Refl
  (\_, (MkLocalState w table) => ExactRight Refl (\(MkLocalState w' table') => Refl))) ModelEmpty

public export
Shape : List Type
Shape = [OwnedTable ToyKey ToyValue toySpecA, OwnedTable ToyKey ToyValue toyEmptySpec]

public export
providerSlot : Slot (OwnedTable ToyKey ToyValue toySpecA) Shape
providerSlot = AtHead

public export
clientSlot : Slot (OwnedTable ToyKey ToyValue toyEmptySpec) Shape
clientSlot = AtTail AtHead

||| Eq. (18) is equality of the whole Gamma; in particular provider installation
||| toggles ambient state and does not assume ambient triviality. Eq. (19)
||| covers both total singleton stages and every inverse origin.
public export
0 paperExact : {frame : Type} ->
  ExactOwnedIndependent {frame} providerTick providerSlot clientSlot [installStage] clientProgram
paperExact = separateOwnedIndependent providerTick providerSlot clientSlot HeadTail [installStage] clientProgram

||| Even the literal total Section-3 effect record is inhabited for the two
||| head effects. No failure projection or undefined inverse is involved.
public export
0 paperHeadExact : {frame : Type} -> Independent {state = FullGamma ToyRuntime frame Shape}
  (singletonEff providerTick providerSlot installStage) (singletonEff providerTick clientSlot (idleStage Nothing))
paperHeadExact = exactSingletons providerTick providerSlot clientSlot HeadTail installStage (idleStage Nothing)

||| Both effects are witnessed effects, not just arbitrary total pairs of
||| functions. The supplier restores its saved row and toggles ambient back.
public export
supplierEffect : {frame : Type} -> EffStar (FullGamma ToyRuntime frame Shape)
supplierEffect = MkEffStar (singletonEff providerTick providerSlot installStage)
  (singletonRecovers providerTick providerSlot installStage recoverWorld (\_ => Refl))
  where
    0 recoverWorld : (w : ToyRuntime) -> providerTick (providerTick w) = w
    recoverWorld (MkToyRuntime False c) = Refl
    recoverWorld (MkToyRuntime True c) = Refl

public export
clientEffect : {frame : Type} -> EffStar (FullGamma ToyRuntime frame Shape)
clientEffect = MkEffStar (singletonEff providerTick clientSlot (idleStage Nothing))
  (singletonRecovers providerTick clientSlot (idleStage Nothing) (\_ => Refl) (\_ => Refl))

public export
NativeState : Type
NativeState = SystemState Nat ToyKey ToyValue ToyRuntime String

public export
names : DecEq Nat
names = %search

public export
keys : DecEq ToyKey
keys = %search

NativeFiber : Type
NativeFiber = Fiber Nat ToyKey ToyValue ToyRuntime String

public export
supplier : Component ToyKey ToyValue ToyRuntime String
supplier = MkComponent toyEmptySpec toySpecA [providerInstall]

public export
0 supplierIsModelled : NativeProgramModel providerTick (componentProgram supplier) [installStage]
supplierIsModelled = case providerIsModelled of
  ModelStep installer _ => ModelStep installer ModelEmpty

freshProvider : NativeFiber
freshProvider = freshFiber supplier Root

loadingProvider : NativeFiber
loadingProvider = setFiberLifecycle freshProvider (Reloading [providerInstall] id EmptyView)

undoInstall : LocalState ToyKey ToyValue ToyRuntime toySpecA -> LocalState ToyKey ToyValue ToyRuntime toySpecA
undoInstall = case runStepEffect providerInstall NoDepValues
  (MkLocalState (MkToyRuntime False False)
    (restrictOwnedPreservingOrder @{keys} (componentProvisions (fiberComponent loadingProvider))
      (ownedValues (fiberTable loadingProvider)))) of
    Right (_, undo) => undo
    Left _ => id

providerActive : NativeFiber
providerActive = setFiberRuntime loadingProvider (ownedA True)
  (Active (pushLocalUndo @{keys} (componentProvisions (fiberComponent loadingProvider)) id undoInstall) EmptyView)

readyClient : NativeFiber
readyClient = setFiberLifecycle (freshFiber client Root) (Reloading [clientStep] id (ProviderView 0 EmptyView))

clientActive : NativeFiber
clientActive = setFiberRuntime readyClient (restrictOwnedPreservingOrder @{keys} toyEmptySpec emptyContext)
  (Active (pushLocalUndo @{keys} toyEmptySpec id id) (ProviderView 0 EmptyView))

s1 : NativeState
s1 = MkSystemState (MkToyRuntime False False) (insertBinding @{names} 0 freshProvider emptyContext Refl)

s2 : NativeState
s2 = MkSystemState (MkToyRuntime False False) (replaceBinding @{names} 0 loadingProvider (registry s1))

s3 : NativeState
s3 = MkSystemState (MkToyRuntime True False) (replaceBinding @{names} 0 providerActive (registry s2))

s4 : NativeState
s4 = MkSystemState (MkToyRuntime True False) (insertBinding @{names} 1 (freshFiber client Root) (registry s3) Refl)

s5 : NativeState
s5 = MkSystemState (MkToyRuntime True False) (replaceBinding @{names} 1 readyClient (registry s4))

public export
endState : NativeState
endState = MkSystemState (MkToyRuntime True False) (replaceBinding @{names} 1 clientActive (registry s5))

0 edge1 : Transition initialSystem s1
edge1 = Fired names keys (OInsert 0 Root supplier) OInsertTag Refl

0 edge2 : Transition s1 s2
edge2 = Fired names keys (LBegin 0) LBeginTag Refl

0 edge3 : Transition s2 s3
edge3 = Fired names keys (LAdvance 0) LFinishTag Refl

0 edge4 : Transition s3 s4
edge4 = Fired names keys (OInsert 1 Root client) OInsertTag Refl

0 edge5 : Transition s4 s5
edge5 = Fired names keys (LBegin 1) LBeginTag Refl

0 finishClient : checkedApplyAction @{names} @{keys} (LAdvance 1) s5 = Just (LFinishTag, endState)
finishClient = Refl

0 edge6 : Transition s5 endState
edge6 = Fired names keys (LAdvance 1) LFinishTag finishClient

public export
0 counterTape : Transitions initialSystem endState
counterTape = MoreTransitions edge1 $ MoreTransitions edge2 $ MoreTransitions edge3 $ MoreTransitions edge4 $
  MoreTransitions edge5 $ MoreTransitions edge6 NoTransitions

public export
0 traceAligned : AlignedTransitions Nat ToyKey ToyRuntime String ToyValue names keys counterTape
traceAligned = AlignedStep _ _ _ _ $ AlignedStep _ _ _ _ $ AlignedStep _ _ _ _ $ AlignedStep _ _ _ _ $
  AlignedStep _ _ _ _ $ AlignedStep _ _ _ _ AlignedEnd

0 activeRows : registryFibers {value = ToyValue} {world = ToyRuntime} {error = String} (registry endState) =
  [Bind 1 clientActive, Bind 0 providerActive]
activeRows = Refl

0 noClientRows : (table : OwnedTable ToyKey ToyValue toyEmptySpec) -> ownedValues table = emptyContext
noClientRows (MkOwnedTable (MkCoeffectContext [] UniqueNil) _) = Refl
noClientRows (MkOwnedTable (MkCoeffectContext (Bind k _ :: _) _) sound) = void (case sound k Here of _ impossible)

0 clientDoesNotProvide : memberKey @{keys} ServiceA (ownedValues (fiberTable clientActive)) = False
clientDoesNotProvide = rewrite noClientRows (fiberTable clientActive) in Refl

0 activeProviderHere : providerOf {value = ToyValue} {world = ToyRuntime} {error = String}
  @{names} @{keys} ServiceA (registry endState) = Just 0
activeProviderHere = replace {p = \rows => providerIn {value = ToyValue} {world = ToyRuntime} {error = String}
    @{names} @{keys} ServiceA rows = Just 0} (sym activeRows) atTwo
  where
    0 atTwo : providerIn {value = ToyValue} {world = ToyRuntime} {error = String} @{names} @{keys}
      ServiceA [Bind 1 clientActive, Bind 0 providerActive] = Just 0
    atTwo = rewrite clientDoesNotProvide in Refl

0 clientTarget : targetFiber @{names} @{keys} clientActive (registry endState) = Just (ProviderView 0 EmptyView)
clientTarget = rewrite activeProviderHere in Refl

0 clientQuiet : quietFiber @{names} @{keys} clientActive (registry endState) = True
clientQuiet = rewrite clientTarget in Refl

0 providerQuiet : quietFiber @{names} @{keys} providerActive (registry endState) = True
providerQuiet = Refl

0 endQuiet : quiet @{names} @{keys} endState = True
endQuiet = rewrite clientQuiet in rewrite providerQuiet in Refl

public export
0 counterHealth : (bindings (registry initialSystem) = [],
  registryWellFormed @{names} @{keys} initialSystem = True,
  quiet @{names} @{keys} endState = True, noFailedFibers endState = True)
counterHealth = (Refl, Refl, endQuiet, Refl)

||| Definition 69 also holds at every actual actor boundary of this tape.
public export
0 counterTotal : TraceComponentsTotal names keys counterTape
counterTotal = extract (checkTraceComponentsTotal names keys counterTape) Refl
  where
    0 extract : (result : Maybe (TraceComponentsTotal names keys counterTape)) ->
      isJust result = True -> TraceComponentsTotal names keys counterTape
    extract Nothing Refl impossible
    extract (Just witness) Refl = witness

public export
0 actualClient : IteratorStage Nat ToyKey ToyRuntime String ToyValue 1 counterTape
actualClient = StageFromAdvance names keys 1 LFinishTag finishClient
  (OccursLater (OccursLater (OccursLater (OccursLater (OccursLater OccursHere)))))
  readyClient Refl [clientStep] id (ProviderView 0 EmptyView) Refl clientStep [] SuffixHere

0 resetProvider : TraceEffectTransformation Nat ToyKey ToyRuntime String ToyValue 0 counterTape
resetProvider = TraceGenerator $ ActualForwardGenerator initialSystem s1 names keys
  (OInsert 0 Root supplier) OInsertTag Refl OccursHere Refl

||| On a reached cut the client can apply, but the replay axiom tests it
||| after the early O-Insert's row reset at that *same* origin. That moves us
||| behind the provider-availability guard, so no successful client iterator
||| outcome is even defined there. This is not a failure of (18) or (19) on
||| the total iterators: O-Insert is not in the monoid (54).
public export
0 noNativeIndependence : Not (TraceIndependent Nat ToyKey ToyRuntime String ToyValue keys counterTape)
noNativeIndependence laws = reject (iteratorYieldsStable laws 1 0 (\case Refl impossible)
  actualClient resetProvider (projectEffectState @{names} s5))
  where
    0 reject : Not (IteratorOutcomeStableUnder keys actualClient
      (runTraceEffectTransformation resetProvider) (projectEffectState @{names} s5))
    reject IteratorOutcomesUndefined impossible
    reject (IteratorFailuresAgree _) impossible
    reject (IteratorSuccessfulYieldsAgree _ _) impossible

||| Specialization of the proposed bridge to the actual tape, with exact
||| callback realization and the literal Def. 19 premise made explicit.
public export
0 exactAdmissionRefuted :
  (NativeProgramModel providerTick (componentProgram supplier) [installStage] ->
   NativeProgramModel providerTick (componentProgram client) clientProgram ->
   Independent (runEff (supplierEffect {frame = Registry Nat ToyKey ToyValue ToyRuntime String}))
     (runEff (clientEffect {frame = Registry Nat ToyKey ToyValue ToyRuntime String})) ->
   TraceIndependent Nat ToyKey ToyRuntime String ToyValue keys counterTape) -> Void
exactAdmissionRefuted bridge = noNativeIndependence (bridge supplierIsModelled clientIsModelled paperHeadExact)
