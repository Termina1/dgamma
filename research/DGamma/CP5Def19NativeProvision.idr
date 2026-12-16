module DGamma.CP5Def19NativeProvision

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP5Def19OwnedIterations
import DGamma.Section3Example

%default total

||| Interpret the owned-stage description in the *literal* callback's local
||| state. Both directions of the full-Γ lift use precisely these power and
||| row actions; the rest of Γ is a frame, not discarded.
public export
interpretLocal : (tick : world -> world) -> OwnedIteration (OwnedTable key value provision) ->
  LocalState key value world provision ->
  (LocalState key value world provision,
   LocalState key value world provision -> LocalState key value world provision)
interpretLocal tick stage (MkLocalState ambient row) =
  (MkLocalState (power (forwardPower stage) tick ambient) (forwardRow stage row),
   \(MkLocalState later current) => MkLocalState (power (inversePower stage) tick later)
     (inverseRow stage row current))

||| Exact implementation correspondence before committed-view resolution.
||| Every supplied capability is covered, not just the value seen on a tape.
public export
data ExactLocalResult : {local, error : Type} ->
  Either error (local, local -> local) -> (local, local -> local) -> Type where
  ExactRight : leftNext = rightNext -> ((probe : local) -> leftUndo probe = rightUndo probe) ->
    ExactLocalResult (Right (leftNext, leftUndo)) (rightNext, rightUndo)

public export
record NativeStageModel (tick : world -> world)
  (step : StepEffect key value world error deps provision)
  (stage : OwnedIteration (OwnedTable key value provision)) where
  constructor MkNativeStageModel
  0 exactTag : registrationYieldTag step = registration stage
  0 exactCallback : (cap : DepValues key value deps) -> (s : LocalState key value world provision) ->
    ExactLocalResult (runStepEffect step cap s) (interpretLocal tick stage s)

||| Witness the full fixed program, whether or not its stages were reached by
||| this trace. The two cons tails encode the exact continuation readback.
public export
data NativeProgramModel : (tick : world -> world) ->
  List (StepEffect key value world error deps provision) ->
  List (OwnedIteration (OwnedTable key value provision)) -> Type where
  ModelEmpty : NativeProgramModel tick [] []
  ModelStep : NativeStageModel tick step stage -> NativeProgramModel tick rest stages ->
    NativeProgramModel tick (step :: rest) (stage :: stages)

public export
providerTick : ToyRuntime -> ToyRuntime
providerTick (MkToyRuntime p c) = MkToyRuntime (not p) c

public export
idleStage : Maybe Nat -> OwnedIteration row
idleStage tag = OwnedStep tag 0 0 id (\_ => id)

public export
installStage : OwnedIteration (OwnedTable ToyKey ToyValue DGamma.Section3Example.toySpecA)
installStage = OwnedStep Nothing 1 1 (\_ => ownedA True) const

public export
providerStages : List (OwnedIteration (OwnedTable ToyKey ToyValue DGamma.Section3Example.toySpecA))
providerStages = [installStage, idleStage Nothing]

0 providerInstalls : (cap : DepValues ToyKey ToyValue []) ->
  (s : LocalState ToyKey ToyValue ToyRuntime DGamma.Section3Example.toySpecA) ->
  ExactLocalResult (runStepEffect DGamma.CalculusChecks.providerInstall cap s)
    (interpretLocal DGamma.CP5Def19NativeProvision.providerTick DGamma.CP5Def19NativeProvision.installStage s)
providerInstalls NoDepValues (MkLocalState (MkToyRuntime p c) table) =
  ExactRight Refl (\(MkLocalState (MkToyRuntime p' c') table') => Refl)

0 providerFinishes : (cap : DepValues ToyKey ToyValue []) ->
  (s : LocalState ToyKey ToyValue ToyRuntime DGamma.Section3Example.toySpecA) ->
  ExactLocalResult (runStepEffect DGamma.CalculusChecks.providerFinish cap s)
    (interpretLocal DGamma.CP5Def19NativeProvision.providerTick (idleStage Nothing) s)
providerFinishes NoDepValues (MkLocalState ambient row) = ExactRight Refl (\(MkLocalState w r) => Refl)

public export
0 providerIsModelled : NativeProgramModel DGamma.CP5Def19NativeProvision.providerTick
  (componentProgram DGamma.CalculusChecks.providerComponent) DGamma.CP5Def19NativeProvision.providerStages
providerIsModelled = ModelStep (MkNativeStageModel Refl providerInstalls)
  (ModelStep (MkNativeStageModel Refl providerFinishes) ModelEmpty)
