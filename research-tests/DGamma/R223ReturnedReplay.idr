module DGamma.R223ReturnedReplay

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.CP5O19SurfaceSpike
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionBlocks
import DGamma.R213TwoProvisionSanction
import DGamma.R214bPairClosed
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213ProvisionSource
import DGamma.R220BATrajectory
import DGamma.R221BirthTransport
import DGamma.R221PairReadEvidence
import DGamma.R221PairReadBA
import DGamma.R221PairReadApplication
import DGamma.R221PairReadReturn
import DGamma.R221PairReadLayout
import DGamma.R221BAInvariantFinal
import DGamma.R222SerialCheckedReplay
import DGamma.R222MacroOccurrence
import DGamma.R222MacroEndpoint
import DGamma.R222SerialReplayR214
import DGamma.R223Lockstep
import DGamma.R223LockstepDiscipline
import DGamma.R223LockstepOccurrence
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| A certificate about the interpreter's actual returned run. The aligned
||| reference is explicit; it is not an output of the source-side swap.
public export
record DisciplinedReplay
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {first, referenceEnd : SystemState name key value world error}
  (reference : Transitions first referenceEnd)
  (requests : List (Action name key value world error)) where
  constructor MkDisciplinedReplay
  returnedReplay : MacroAlignedReplay name key world error value nameEq keyEq first requests
  0 isComputedReplay : macroReplayRequestsAligned nameEq keyEq first requests = Just returnedReplay
  0 returnedLockstep : NativeLockstep reference (alignedReplayTrace returnedReplay)
  0 returnedDiscipline : RegistrationDiscipline protocol nameEq (alignedReplayTrace returnedReplay)

||| Use a successful endpoint observation to eliminate Nothing. Then index
||| the registration discipline by that very result, not a reference trace.
export
0 disciplineComputedReplay :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, referenceEnd : SystemState name key value world error} ->
  (reference : Transitions first referenceEnd) ->
  AlignedTransitions name key world error value nameEq keyEq reference ->
  RegistrationDiscipline protocol nameEq reference ->
  (requests : List (Action name key value world error)) -> macroNativeWord reference = requests ->
  (observed : Maybe (MacroAlignedReplay name key world error value nameEq keyEq first requests)) ->
  macroReplayRequestsAligned nameEq keyEq first requests = observed ->
  map alignedReplayEnd observed = Just referenceEnd ->
  DisciplinedReplay name key world error value protocol nameEq keyEq reference requests
disciplineComputedReplay protocol nameEq keyEq reference aligned discipline requests word Nothing computed success =
  case success of Refl impossible
disciplineComputedReplay protocol nameEq keyEq reference aligned discipline requests word (Just reached) computed success =
  finish (lockstepFromAlignedWord nameEq keyEq aligned (alignedReplayDictionaries reached)
    (trans word (sym (alignedReplayExactWord reached))))
  where
    0 finish : NativeLockstep reference (alignedReplayTrace reached) ->
      DisciplinedReplay name key world error value protocol nameEq keyEq reference requests
    finish paired = MkDisciplinedReplay reached computed paired
      (lockstepRegistrationDiscipline protocol nameEq paired discipline)

||| Generic lockstep transfer from an independently supplied, licensed
||| reference on the same word. Nothing asserts that a source block swap
||| has such a reference, or produces the reference from source safety.
export
0 replayDisciplineFromReference :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, referenceEnd : SystemState name key value world error} ->
  (reference : Transitions first referenceEnd) ->
  AlignedTransitions name key world error value nameEq keyEq reference ->
  RegistrationDiscipline protocol nameEq reference ->
  (requests : List (Action name key value world error)) -> macroNativeWord reference = requests ->
  DisciplinedReplay name key world error value protocol nameEq keyEq reference requests
replayDisciplineFromReference protocol nameEq keyEq {first} reference aligned discipline requests word =
  disciplineComputedReplay protocol nameEq keyEq reference aligned discipline requests word
    (macroReplayRequestsAligned nameEq keyEq first requests) Refl
    (trans (cong (\script => map alignedReplayEnd (macroReplayRequestsAligned nameEq keyEq first script)) (sym word))
      (r222AlignedInterpreterReaches nameEq keyEq reference aligned))

||| The exact aligned replay called on the original R214 blocks' request
||| word now has its own discipline. R222's P26 certifies success. The prior
||| BA is independent reference evidence, never an input to the evaluator.
export
0 r223R214DisciplinedReplay :
  DisciplinedReplay Nat ToyKey ToyRuntime String ToyValue r174ProvisionProtocol
    (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (licensedTrace (snd r220BAPlan))
    (macroNativeWord (traceBeforeBlock r213PairLeftBlock) ++
     map (macroRenameAction (renameForward r220NameSwap)) (macroNativeWord (actorBlockTrace r213PairRightBlock)) ++
     map (macroRenameAction (renameForward r220NameSwap)) (macroNativeWord (actorBlockTrace r213PairLeftBlock)) ++
     macroNativeWord (traceAfterBlock r213PairRightBlock))
r223R214DisciplinedReplay = disciplineComputedReplay r174ProvisionProtocol
  (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
  (licensedTrace (snd r220BAPlan)) (licensedAlignment (snd r220BAPlan)) (fst (snd r220ReachedDiscipline))
  _ r222R214ReplayedWord _ Refl r222R214AlignedReplayEnd
