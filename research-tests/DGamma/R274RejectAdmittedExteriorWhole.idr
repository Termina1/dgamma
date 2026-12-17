module DGamma.R274RejectAdmittedExteriorWhole

import Control.Relation
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R261TargetInterval
import DGamma.R263LocatedCore
import DGamma.R266OpeningHistory
import DGamma.R266ResidualEnd
import DGamma.R266ResidualPrefix
import DGamma.R266ResidualTerminal
import DGamma.R269LocatedSweep
import DGamma.R269Sweep
import DGamma.R269WalkAdmission
import DGamma.R272ReadTerminalOpening
import DGamma.R272TerminalOpeningSites
import DGamma.R274FirstExteriorRejectsPlan

%default total
%unbound_implicits off

||| Specialize the first-plan obstruction to the actual R263 opening
||| followed by its admitted R269 strict walk. Same tape alone is not
||| enough: the candidate has to use this very finite history.
public export
0 r274RejectAdmittedExteriorWhole : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, sourceAt, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin sourceAt} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))} ->
  (interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run) ->
  R263LocatedCore block interval -> {core : Transitions start bound} ->
  (walk : R266ResidualPrefix (targetRootCursor interval) owner core (transitionCount core)) -> R269WalkAdmission walk ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder (cursorTrace (rootCursor packet))} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap (cursorTrace (rootCursor packet))
    blocks (cursorBundle (rootCursor packet))} ->
  Either (LT sourceAt (transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))))
    (LTE (transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) +
      actorBlockTransitionCount (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) sourceAt) ->
  (whole : WholeBlockSwapDerivation name key world error value protocol nameEq keyEq swap (cursorTrace (rootCursor packet))
    blocks (cursorBundle (rootCursor packet)) safety (cursorTrace (rootCursor (terminalRoot (r266ResidualEnd walk))))) ->
  o19AppendFinite (r266OpeningHistory (targetTerminal interval)) (residualHistory (r266ResidualEnd walk)) =
    nonEmptyToFiniteAdjacentSwapDerivation (nonEmptyBlockDerivation whole) -> Void
r274RejectAdmittedExteriorWhole {packet} {sourceAt} {owner} {root} {component} interval located walk admitted exterior whole exact =
  refute (r272ReadTerminalOpening interval located walk admitted)
  where
    0 refute : R272TerminalOpeningSites owner root component sourceAt (targetRootOrdinal interval) (residualEndAt (r266ResidualEnd walk))
      (cursorTrace (rootCursor (terminalRoot (r266ResidualEnd walk)))) -> Void
    refute opened = r274FirstExteriorRejectsPlan
      (replace {p = R269Sweep sourceAt (residualEndAt (r266ResidualEnd walk))} exact (r269LocatedSweep interval walk admitted))
      (transitive (lteSuccRight (beginBeforeOpeningFinish opened))
        (replace {p = \at => LTE at (residualEndAt (r266ResidualEnd walk))}
          (sym (finishJustBeforeOriginalPending opened)) (openedPendingLeTerminal opened)))
      (rootSite packet) exterior (\l, r, member => fst (everyCrossingUsesSelectedBlocks whole l r member)) (blockCrossingPlan whole)
