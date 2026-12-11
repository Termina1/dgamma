module DGamma.R230LegacyNominalProducer

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19ActualCartesianSpike
import DGamma.R222MacroAdjacentLayout
import DGamma.R222MacroEndpoint
import DGamma.R222MacroOccurrence
import DGamma.R224LegacyCoordinates
import DGamma.R225ActualLegacySites
import DGamma.R227ContextSites
import DGamma.R227EmptyRootSyntax
import DGamma.R227LegacyContextWindows
import DGamma.R227LegacyContextNominal
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Exact R222 return telescope: the physical layout uses these two
||| selected members of this returned nominal decomposition.
public export
0 legacyNominalMacroResult :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} ->
  (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, sourceFinal : SystemState name key value world error} ->
  (original : Transitions initial sourceFinal) ->
  (sourceBlocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder original) ->
  (sourcePremises : ReplayInvariantBundle name key world error value protocol nameEq keyEq original) ->
  (safe : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap original sourceBlocks sourcePremises) ->
  Type
legacyNominalMacroResult {name} {key} {world} {error} {value} nameEq keyEq protocol {targetOrder} swap {initial} original sourceBlocks sourcePremises safe =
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
