module DGamma.R223ReturnedReplay

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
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

||| Interpret the already checked R221 physical homomorphism in R222's
||| compositional kernel. The source and reference are the same old pair.
export
0 r223R214ReferenceBoundary : MacroBoundaryKernel Nat ToyKey ToyRuntime String ToyValue
  (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) r220NameSwap r220PositionSwap
  (licensedTrace r213PairPlan) (licensedTrace (snd r220BAPlan))
r223R214ReferenceBoundary = MkMacroBoundaryKernel
  (MkMacroOccurrenceTransport forward backward) r220LiteralSameInputs r220RenamedEndpoint
  where
    0 labelAgrees : (a : Action Nat ToyKey ToyValue ToyRuntime String) ->
      r220RenameAction a = macroRenameAction (renameForward r220NameSwap) a
    labelAgrees (OInsert n Root c) = Refl
    labelAgrees (OInsert n (ChildOf p) c) = Refl
    labelAgrees (ORetire n) = Refl
    labelAgrees (ORemove n) = Refl
    labelAgrees (LBegin n) = Refl
    labelAgrees (LAdvance n) = Refl
    labelAgrees (LDivert n) = Refl
    labelAgrees (LLeave n) = Refl
    labelAgrees (LUnload n) = Refl

    0 forward : {a : Action Nat ToyKey ToyValue ToyRuntime String} ->
      (hit : LocatedActionOccurrence a (licensedTrace r213PairPlan)) ->
      MacroImage Nat ToyKey ToyRuntime String ToyValue
        (renameForward r220NameSwap) (renameForward r220PositionSwap)
        {source = licensedTrace r213PairPlan} {target = licensedTrace (snd r220BAPlan)} hit
    forward {a} hit = case r221ForwardOccurrence hit of
      (arrived ** (ordinal, tag)) => MkMacroImage (r220RenameAction a) arrived (labelAgrees a) ordinal tag

    0 backward : {a : Action Nat ToyKey ToyValue ToyRuntime String} ->
      (hit : LocatedActionOccurrence a (licensedTrace (snd r220BAPlan))) ->
      MacroImage Nat ToyKey ToyRuntime String ToyValue
        (renameBackward r220NameSwap) (renameBackward r220PositionSwap)
        {source = licensedTrace (snd r220BAPlan)} {target = licensedTrace r213PairPlan} hit
    backward {a} hit = case r221BackwardOccurrence hit of
      (arrived ** (ordinal, tag)) => MkMacroImage (r220RenameAction a) arrived (labelAgrees a) ordinal tag

||| Physical birth maps on both traces of the same kernel. The stamp is
||| formed from the returned typed occurrence, not assigned by a free field.
public export
record MacroBoundaryBirths
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key)
  (names : NameBijection name) (coords : NameBijection Nat)
  {first, leftEnd, rightEnd : SystemState name key value world error}
  (left : Transitions first leftEnd) (right : Transitions first rightEnd) where
  constructor MkMacroBoundaryBirths
  0 physicalKernel : MacroBoundaryKernel name key world error value nameEq keyEq names coords left right
  0 typedBirthRight : {n : name} -> {parent : Parent name} -> {c : Component key value world error} ->
    (born : LocatedActionOccurrence (OInsert n parent c) left) ->
    (arrived : LocatedActionOccurrence (OInsert (renameForward names n)
      (macroRenameParent (renameForward names) parent) c) right **
      (locatedActionOrdinal arrived = locatedActionOrdinal
        (arrivedOccurrence (toMacroRight (macroEdgeOccurrences physicalKernel) born)),
       transitionTag (locatedTransition arrived) = transitionTag (locatedTransition born),
       generationForward (macroGenerationMap names coords) (locatedRegistrationGeneration born) =
         locatedRegistrationGeneration arrived))
  0 typedBirthLeft : {n : name} -> {parent : Parent name} -> {c : Component key value world error} ->
    (born : LocatedActionOccurrence (OInsert n parent c) right) ->
    (arrived : LocatedActionOccurrence (OInsert (renameBackward names n)
      (macroRenameParent (renameBackward names) parent) c) left **
      (locatedActionOrdinal arrived = locatedActionOrdinal
        (arrivedOccurrence (toMacroLeft (macroEdgeOccurrences physicalKernel) born)),
       transitionTag (locatedTransition arrived) = transitionTag (locatedTransition born),
       generationBackward (macroGenerationMap names coords) (locatedRegistrationGeneration born) =
         locatedRegistrationGeneration arrived))

||| Original AB to the actual evaluated BA: compose the independently
||| certified old macro with fresh same-slot transport to the computed run.
||| Both typed birth functions use the composed returned occurrences;
||| external inputs remain literal via the kernel's separate field.
export
0 r223R214ComputedBirthBoundary : MacroBoundaryBirths Nat ToyKey ToyRuntime String ToyValue
  (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
  (composeNameBijection r220NameSwap identityNameBijection)
  (composeNameBijection r220PositionSwap identityNameBijection)
  (licensedTrace r213PairPlan) (alignedReplayTrace (returnedReplay r223R214DisciplinedReplay))
r223R214ComputedBirthBoundary = attach (macroBoundaryCompose
  (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
  r220NameSwap identityNameBijection r220PositionSwap identityNameBijection
  r223R214ReferenceBoundary (lockstepMacroBoundary (the (DecEq Nat) %search)
    (the (DecEq ToyKey) %search) (returnedLockstep r223R214DisciplinedReplay)))
  where
    0 attach : {l, r : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
      {left : Transitions (r213PairCut 0) l} -> {right : Transitions (r213PairCut 0) r} ->
      {names : NameBijection Nat} -> {coords : NameBijection Nat} ->
      (kernel : MacroBoundaryKernel Nat ToyKey ToyRuntime String ToyValue
        (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) names coords left right) ->
      MacroBoundaryBirths Nat ToyKey ToyRuntime String ToyValue
        (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) names coords left right
    attach {names} {coords} kernel = MkMacroBoundaryBirths kernel
      (macroForwardBirth names coords (macroEdgeOccurrences kernel))
      (macroBackwardBirth names coords (macroEdgeOccurrences kernel))
