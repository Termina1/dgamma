module DGamma.R272RejectOperationalStopTarget

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R258RootCursor
import DGamma.R266CrossedWidth
import DGamma.R266ResidualEnd
import DGamma.R266ResidualPrefix
import DGamma.R266ResidualTerminal
import DGamma.R268CollectResidue
import DGamma.R268NativeCut
import DGamma.R268TerminalOwner
import DGamma.R272CoreFinish
import DGamma.R272RemainingFinishRejectsBlock
import DGamma.R272StopGeometry

%default total
%unbound_implicits off

||| Refute promoting this exact stopped tape to the operational target
||| when its selected owner remains in order and has a surviving Finish.
||| No statement about other reached tapes or other target orders.
public export
0 r272RejectOperationalStopTarget : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, sourceAt, at : Nat} ->
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin at} ->
  {core : Transitions start bound} -> (walk : R266ResidualPrefix old owner core (transitionCount core)) ->
  R272StopGeometry {sourceAt} walk -> R272CoreFinish owner (cutBack (originalOwnerSplit (r268CollectResidue walk))) ->
  {sourceOrder, targetOrder : List name} -> Elem owner targetOrder ->
  {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {fromEnd : SystemState name key value world error} -> {fromTape : Transitions initial fromEnd} ->
  {fromBlocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder fromTape} ->
  {fromPremises : ReplayInvariantBundle name key world error value protocol nameEq keyEq fromTape} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap fromTape fromBlocks fromPremises} ->
  (step : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap fromTape fromBlocks fromPremises safety) ->
  Not (the (state : SystemState name key value world error ** Transitions initial state)
    (blockSwapFinal step ** blockSwapTrace step) =
    (cursorFinal (rootCursor (terminalRoot (r266ResidualEnd walk))) ** cursorTrace (rootCursor (terminalRoot (r266ResidualEnd walk)))))
r272RejectOperationalStopTarget {name} {key} {world} {error} {value} {nameEq} {keyEq} {owner}
    walk geometry finish {targetOrder} member step exact =
  r272RemainingFinishRejectsBlock walk geometry finish
    (decomposedBlock (replace {p = \pack => ActorBlockDecomposition name key world error value nameEq keyEq targetOrder (DPair.snd pack)}
      exact (blockSwapBlocks step)) owner member)
