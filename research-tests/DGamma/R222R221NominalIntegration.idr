module DGamma.R222R221NominalIntegration

import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionSanction
import DGamma.R214bPairClosed
import DGamma.R220BATrajectory
import DGamma.R221BABlockFields
import DGamma.R221BAInvariantFinal
import DGamma.Coeffects
import DGamma.R222MacroAdjacentLayout
import DGamma.R222MacroEndpoint
import DGamma.R222MacroOccurrence
import Data.Nat
import DGamma.R174O17ProvisionProtocol
import DGamma.Section3Example
import Data.List
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Nominal reached decomposition only. Uses previously checked fields on
||| the exact returned BA; no second trajectory or counterexample is built.
export
0 r222ReachedNominalDecomposition : ActorBlockDecomposition Nat ToyKey ToyRuntime String ToyValue
  (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) [0,4] (licensedTrace (snd r220BAPlan))
r222ReachedNominalDecomposition = MkActorBlockDecomposition r221BABlockFor
  r221BABlocksOrdered r221BABlockRangesDisjoint r221BALifecycleCoverage

||| Read back the nominal source/target decompositions with exact source
||| safety and actual target invariants, not a purported macro producer.
export
0 r222R221NominalCapital :
  ( AdjacentActorSwapSafety Nat ToyKey ToyRuntime String ToyValue r174ProvisionProtocol
      (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) r213PairSwap
      (licensedTrace r213PairPlan) r213PairDecomposition r214bPairBundle
  , (reached : ActorBlockDecomposition Nat ToyKey ToyRuntime String ToyValue
      (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) [0,4] (licensedTrace (snd r220BAPlan)) **
    ReplayInvariantBundle Nat ToyKey ToyRuntime String ToyValue r174ProvisionProtocol
      (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (licensedTrace (snd r220BAPlan))))
r222R221NominalCapital = (r214bPairSafety, (r222ReachedNominalDecomposition ** r221BAReplayInvariantBundle))

||| TYPE ONLY: no unrestricted source-side producer is supplied. The old
||| source uniqueness/safety hypotheses are retained; all reached capital,
||| endpoint and native layout facts are results, not caller premises.
export
0 RenamedMacroSourceProducerObligation : Type
RenamedMacroSourceProducerObligation =
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} ->
  (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, sourceFinal : SystemState name key value world error} ->
  (original : Transitions initial sourceFinal) ->
  (sourceBlocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder original) ->
  (sourcePremises : ReplayInvariantBundle name key world error value protocol nameEq keyEq original) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq original) ->
  (safe : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap original sourceBlocks sourcePremises) ->
  (reachedFinal : SystemState name key value world error **
    reached : Transitions initial reachedFinal **
    reachedBlocks : ActorBlockDecomposition name key world error value nameEq keyEq targetOrder reached **
    rightMember : Elem (actorRight swap) targetOrder ** leftMember : Elem (actorLeft swap) targetOrder **
    rho : NameBijection name ** pi : NameBijection Nat **
    (ReplayInvariantBundle name key world error value protocol nameEq keyEq reached,
     MacroBoundaryKernel name key world error value nameEq keyEq rho pi original reached,
     MacroAdjacentLayout name key world error value nameEq keyEq
       (decomposedBlock sourceBlocks (actorLeft swap) (safetyLeftInOrder safe))
       (decomposedBlock sourceBlocks (actorRight swap) (safetyRightInOrder safe))
       (decomposedBlock reachedBlocks (actorRight swap) rightMember)
       (decomposedBlock reachedBlocks (actorLeft swap) leftMember) pi,
     (selected : name) -> (fiber : Fiber name key value world error) ->
       lookupFiber @{nameEq} selected (registry initial) = Just fiber -> renameForward rho selected = selected,
     (selected : name) -> Not (renameForward rho selected = selected) ->
       (parent : Parent name ** component : Component key value world error **
         Either
           (LocatedActionOccurrence (OInsert selected parent component)
             (blockBody (decomposedBlock sourceBlocks (actorLeft swap) (safetyLeftInOrder safe))))
           (LocatedActionOccurrence (OInsert selected parent component)
             (blockBody (decomposedBlock sourceBlocks (actorRight swap) (safetyRightInOrder safe))))),
     {a : Action name key value world error} -> (hit : LocatedActionOccurrence a original) ->
       LTE (transitionCount (traceBeforeBlock (decomposedBlock sourceBlocks (actorRight swap) (safetyRightInOrder safe))) +
            actorBlockTransitionCount (decomposedBlock sourceBlocks (actorRight swap) (safetyRightInOrder safe))) (locatedActionOrdinal hit) ->
       macroRenameAction (renameForward rho) a = a,
     {a : Action name key value world error} -> (hit : LocatedActionOccurrence a reached) ->
       LTE (transitionCount (traceBeforeBlock (decomposedBlock reachedBlocks (actorLeft swap) leftMember)) +
            actorBlockTransitionCount (decomposedBlock reachedBlocks (actorLeft swap) leftMember)) (locatedActionOrdinal hit) ->
       macroRenameAction (renameBackward rho) a = a))

||| Eliminate a hypothetical opaque producer at an original input. The
||| continuation reads the actual selections returned by that application.
export
0 elimRenamedMacroSourceProducer :
  {name, key, world, error, answer : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} ->
  (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, sourceFinal : SystemState name key value world error} ->
  (original : Transitions initial sourceFinal) ->
  (sourceBlocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder original) ->
  (sourcePremises : ReplayInvariantBundle name key world error value protocol nameEq keyEq original) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq original) ->
  (safe : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap original sourceBlocks sourcePremises) ->
  (0 producer : RenamedMacroSourceProducerObligation) ->
  (0 consume : (reachedFinal : SystemState name key value world error) ->
    (reached : Transitions initial reachedFinal) ->
    (reachedBlocks : ActorBlockDecomposition name key world error value nameEq keyEq targetOrder reached) ->
    (rightMember : Elem (actorRight swap) targetOrder) -> (leftMember : Elem (actorLeft swap) targetOrder) ->
    (rho : NameBijection name) -> (pi : NameBijection Nat) ->
    ReplayInvariantBundle name key world error value protocol nameEq keyEq reached ->
    MacroBoundaryKernel name key world error value nameEq keyEq rho pi original reached ->
    MacroAdjacentLayout name key world error value nameEq keyEq
      (decomposedBlock sourceBlocks (actorLeft swap) (safetyLeftInOrder safe))
      (decomposedBlock sourceBlocks (actorRight swap) (safetyRightInOrder safe))
      (decomposedBlock reachedBlocks (actorRight swap) rightMember)
      (decomposedBlock reachedBlocks (actorLeft swap) leftMember) pi -> answer) ->
  answer
elimRenamedMacroSourceProducer nameEq keyEq protocol swap original sourceBlocks sourcePremises unique safe producer consume =
  case producer nameEq keyEq protocol swap original sourceBlocks sourcePremises unique safe of
    (reachedFinal ** reached ** reachedBlocks ** rightMember ** leftMember ** rho ** pi **
      (bundle, kernel, layout, _, _, _, _)) =>
        consume reachedFinal reached reachedBlocks rightMember leftMember rho pi bundle kernel layout
