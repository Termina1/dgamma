module DGamma.R272StoppedDecompositionCut

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R266CrossedWidth
import DGamma.R266OccursOffset
import DGamma.R266ResidualEnd
import DGamma.R266ResidualPrefix
import DGamma.R266ResidualTerminal
import DGamma.R268CollectResidue
import DGamma.R268NativeCut
import DGamma.R268TerminalOwner
import DGamma.R272CoreFinish
import DGamma.R272PostPendingNotBodyStart
import DGamma.R272ReadRemainingFinish
import DGamma.R272RemainingFinishRejectsBlock
import DGamma.R272StopGeometry
import DGamma.R272TerminalOpeningSites

%default total
%unbound_implicits off

||| On the exact WidthStop tape, distinguish a remaining Finish (which
||| obstructs the operational decomposition for any order containing the
||| owner) from absence in this residue. Only the exact post-pending body
||| cut is excluded in both branches; the negative scan is not a block.
public export
0 r272StoppedDecompositionCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, sourceAt, at : Nat} ->
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin at} ->
  {core : Transitions start bound} -> (walk : R266ResidualPrefix old owner core (transitionCount core)) ->
  R272StopGeometry {sourceAt} walk -> {order : List name} -> Elem owner order ->
  ((block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner
       (cursorTrace (rootCursor (terminalRoot (r266ResidualEnd walk))))) ->
       Not (transitionCount (prefixToBlockOpening block) = S (residualEndAt (r266ResidualEnd walk))),
   Either (Not (R272CoreFinish owner (cutBack (originalOwnerSplit (r268CollectResidue walk)))))
     (finish : R272CoreFinish owner (cutBack (originalOwnerSplit (r268CollectResidue walk))) **
       (R239MeasuredSite (LAdvance owner) LFinishTag
         (S (residualEndAt (r266ResidualEnd walk)) + r266OccursOffset (finishOccurrence finish))
         (cursorTrace (rootCursor (terminalRoot (r266ResidualEnd walk)))),
        Not (ActorBlockDecomposition name key world error value nameEq keyEq order
           (cursorTrace (rootCursor (terminalRoot (r266ResidualEnd walk))))))))
r272StoppedDecompositionCut {nameEq} {keyEq} {owner} walk geometry member =
  (r272PostPendingNotBodyStart (reachedPending (stopOpeningSites geometry)), case remainingFinishDecision geometry of
    No clear => Left clear
    Yes finish => Right (finish **
      (r272ReadRemainingFinish (r266ResidualEnd walk) (r268CollectResidue walk) finish,
       \blocks => r272RemainingFinishRejectsBlock walk geometry finish (decomposedBlock blocks owner member))))
