module DGamma.R220PrintedIterator

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP5PrintedDef60
import DGamma.CP5PrintedSimeq
import DGamma.Metatheory
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213ProvisionIndependence
import DGamma.Section3Example
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

public export
PairPrintedState : Type
PairPrintedState = PrintedState Nat ToyKey ToyValue ToyRuntime String

public export
PairComponent : Type
PairComponent = Component ToyKey ToyValue ToyRuntime String

public export
data PairStage = ParentIter | InstallIter | FinishIter

public export
stageComponent : PairStage -> PairComponent
stageComponent ParentIter = r174ProvisionParent
stageComponent InstallIter = DGamma.CalculusChecks.providerComponent
stageComponent FinishIter = DGamma.CalculusChecks.providerComponent

public export
stageCode : (stage : PairStage) -> StepEffect ToyKey ToyValue ToyRuntime String
  (dependencies (componentDependencies (stageComponent stage)))
  (componentProvisions (stageComponent stage))
stageCode ParentIter = r174ProvisionParentStep
stageCode InstallIter = providerInstall
stageCode FinishIter = providerFinish

public export
stageNext : PairStage -> Maybe PairStage
stageNext ParentIter = Nothing
stageNext InstallIter = Just FinishIter
stageNext FinishIter = Nothing

public export
stageRegistered : PairStage -> Maybe PairComponent
stageRegistered stage = registrationYieldTag (stageCode stage) >>= r174ProvisionCatalog

public export
pairPrintedNameEq : DecEq Nat
pairPrintedNameEq = %search

public export
pairPrintedKeyEq : DecEq ToyKey
pairPrintedKeyEq = %search

public export
PairRows : Type
PairRows = CoeffectContext ToyKey ToyValue

public export
pairOwn : Nat -> PairPrintedState -> PairRows
pairOwn actor state = effectTables (printedEffects state) actor

public export
providerRows : PairRows -> PairRows
providerRows = ownedValues . restrictOwnedPreservingOrder @{pairPrintedKeyEq} toySpecA

public export
toggleProvider : ToyRuntime -> ToyRuntime
toggleProvider (MkToyRuntime provider consumer) = MkToyRuntime (not provider) consumer

||| Evaluate on the frozen controls of any probe, even if the owner happened
||| not to be present in that registry. No Table-1 control edit is applied.
public export
pairWrite : Nat -> (ToyRuntime -> ToyRuntime) -> (PairRows -> PairRows) -> PairPrintedState -> PairPrintedState
pairWrite actor ambient rows (MkPrintedState fibers runtime) =
  MkPrintedState fibers (setEffectTable @{pairPrintedNameEq} actor
    (rows (effectTables runtime actor)) (setEffectAmbient (ambient (effectAmbient runtime)) runtime))

public export
stageForward : PairStage -> Nat -> PairPrintedState -> PairPrintedState
stageForward ParentIter actor = pairWrite actor id (const emptyContext)
stageForward InstallIter actor = pairWrite actor toggleProvider (const (contextA True))
stageForward FinishIter actor = pairWrite actor id providerRows

public export
stageUndo : PairStage -> Nat -> PairPrintedState -> PairPrintedState -> PairPrintedState
stageUndo ParentIter actor origin = pairWrite actor id (const emptyContext)
stageUndo InstallIter actor origin = pairWrite actor toggleProvider (const (providerRows (pairOwn actor origin)))
stageUndo FinishIter actor origin = pairWrite actor id providerRows

||| Split-callback interpretation: the tag is merely metadata here. In
||| particular ParentIter does not perform the Def. 47 registration.
public export
pairSplitStep : Nat -> PairStage -> PairPrintedState -> Maybe (PrintedYield PairPrintedState PairStage PairComponent)
pairSplitStep actor stage origin = Just (MkPrintedYield (stageForward stage actor origin)
  (Just . stageUndo stage actor origin) (stageNext stage) (stageRegistered stage))

-- Perform the real Table-1 guard and control change. The origin's
-- explicit effect tables shadow the registry's stored rows; insert also
-- resets that shadow row, just as the real O-Insert initializes it empty.
public export
pairRule : Action Nat ToyKey ToyValue ToyRuntime String ->
  PairPrintedState -> Maybe (Registry Nat ToyKey ToyValue ToyRuntime String)
pairRule action (MkPrintedState fibers runtime) = map (registry . snd)
  (applyAction @{pairPrintedNameEq} @{pairPrintedKeyEq} action
    (MkSystemState (effectAmbient runtime) fibers))

public export
pairAtomicRetire : Nat -> PairPrintedState -> Maybe PairPrintedState
pairAtomicRetire drawn probe = map (\fibers => MkPrintedState fibers (printedEffects probe))
  (pairRule (ORetire drawn) probe)

public export
pairAtomicRegister : (actor, drawn : Nat) -> PairComponent -> PairPrintedState ->
  Maybe (PrintedYield PairPrintedState PairStage PairComponent)
pairAtomicRegister actor drawn child origin =
  map (\fibers => MkPrintedYield (MkPrintedState fibers
      (setEffectTable @{pairPrintedNameEq} drawn emptyContext (printedEffects origin)))
    (pairAtomicRetire drawn) Nothing (Just child))
    (pairRule (OInsert drawn (ChildOf actor) child) origin)

||| For a supplied resolution of the name draw, the registering stage takes
||| O-Insert *in place of* its local state map (Def. 47). A disabled insert
||| has no yield. Nonregistering stages are the native provider callbacks.
public export
pairAtomicStep : (draw : Nat -> Nat) -> Nat -> PairStage -> PairPrintedState ->
  Maybe (PrintedYield PairPrintedState PairStage PairComponent)
pairAtomicStep draw actor ParentIter origin = stageRegistered ParentIter >>= \child =>
  pairAtomicRegister actor (draw actor) child origin
pairAtomicStep _ actor InstallIter origin = pairSplitStep actor InstallIter origin
pairAtomicStep _ actor FinishIter origin = pairSplitStep actor FinishIter origin

public export
stageView : (stage : PairStage) -> View Nat (dependencies (componentDependencies (stageComponent stage)))
stageView ParentIter = EmptyView
stageView InstallIter = EmptyView
stageView FinishIter = EmptyView

public export
stageRest : (stage : PairStage) -> List (StepEffect ToyKey ToyValue ToyRuntime String
  (dependencies (componentDependencies (stageComponent stage))) (componentProvisions (stageComponent stage)))
stageRest ParentIter = []
stageRest InstallIter = [providerFinish]
stageRest FinishIter = []

||| Read back the successful forward and inverse of the native component
||| callback, with its exact remaining code, at every split probe.
export
0 pairStageNative : (stage : PairStage) -> (actor : Nat) -> (origin : PairPrintedState) ->
  (undo : PartialEffectMap Nat ToyKey ToyValue ToyRuntime **
    (iteratorStageOutcomeComponentData pairPrintedNameEq pairPrintedKeyEq actor (stageComponent stage)
      (stageView stage) (stageCode stage) (stageRest stage) (printedEffects origin) =
     Just (IteratorYielded (printedEffects (stageForward stage actor origin)) undo
       (MkIteratorContinuation (stageRest stage))),
     (probe : PairPrintedState) -> undo (printedEffects probe) =
       Just (printedEffects (stageUndo stage actor origin probe))))
pairStageNative ParentIter actor (MkPrintedState fibers (MkEffectState ambient tables)) =
  (yieldedInverseEffectMap pairPrintedNameEq pairPrintedKeyEq actor DGamma.CalculusChecks.toyEmptySpec id **
    ((rewrite noOwnedValues (restrictOwnedPreservingOrder @{pairPrintedKeyEq}
       DGamma.CalculusChecks.toyEmptySpec (tables actor)) in Refl), readProbe))
  where
    0 readProbe : (probe : PairPrintedState) ->
      yieldedInverseEffectMap pairPrintedNameEq pairPrintedKeyEq actor DGamma.CalculusChecks.toyEmptySpec id
        (printedEffects probe) = Just (printedEffects (stageUndo ParentIter actor
          (MkPrintedState fibers (MkEffectState ambient tables)) probe))
    readProbe (MkPrintedState _ (MkEffectState _ probeRows)) =
      rewrite noOwnedValues (restrictOwnedPreservingOrder @{pairPrintedKeyEq}
        DGamma.CalculusChecks.toyEmptySpec (probeRows actor)) in Refl
pairStageNative InstallIter actor (MkPrintedState fibers (MkEffectState (MkToyRuntime provider consumer) tables)) =
  (_ ** (Refl, \(MkPrintedState _ (MkEffectState (MkToyRuntime _ _) _)) => Refl))
pairStageNative FinishIter actor (MkPrintedState fibers (MkEffectState ambient tables)) =
  (_ ** (Refl, \(MkPrintedState _ (MkEffectState _ _)) => Refl))

||| The two seeds are the literal full programs carried by the births;
||| the nonempty continuation is exactly the provider's second stage.
export
0 pairInitialPrograms :
  (componentProgram (stageComponent ParentIter) = stageCode ParentIter :: stageRest ParentIter,
   componentProgram (stageComponent InstallIter) = stageCode InstallIter :: stageRest InstallIter,
   stageRest InstallIter = stageCode FinishIter :: stageRest FinishIter)
pairInitialPrograms = (Refl, Refl, Refl)

||| Native no-write only covers the tape's actual rule maps and its reached
||| iterator descriptors. Def. 60's family contains this dormant provider
||| forward as well. A no-write law over the *whole paper monoid* would not
||| be inhabited by the unmodified fixture.
export
0 dormantProviderWritesAmbient : (actor : Nat) ->
  let origin = the PairPrintedState (MkPrintedState emptyContext
        (MkEffectState (MkToyRuntime False False) (\_ => emptyContext)))
      out = stageForward InstallIter actor origin
  in Not (effectAmbient (printedEffects out) = effectAmbient (printedEffects origin))
dormantProviderWritesAmbient actor Refl impossible
