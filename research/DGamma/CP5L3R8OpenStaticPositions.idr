module DGamma.CP5L3R8OpenStaticPositions

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R7SharedProgramTagPositions
import DGamma.CP5L3R8BlockedCursorAccount
import DGamma.CP5L3R8ClosedCursorPlacement
import DGamma.CP5L3R8OpenBlockedRow
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.Metatheory
import Data.Fin
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| If the same-program comparison succeeded, the unresolved observation
||| recovers the two distinct static membership-selected slots. These
||| slots remain separate from the observed native cursor positions.
export
0 l3r8OpenStaticPositions :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  {actor : name} ->
  {0 matched : GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs)} ->
  {cell : BlockedSharedOriginalCell name key world error value nameEq keyEq inputs leftCapital rightCapital actor} ->
  (unresolved : L3R8OpenBlockedRow name key world error value protocol nameEq keyEq inputs leftCapital rightCapital matched cell) ->
  Maybe
    (p : Fin (length (componentProgram (fiberComponent (parentFiberAtYield (locatedYield (leftPlacement (openAccount unresolved))))))) **
     q : Fin (length (componentProgram (fiberComponent (parentFiberAtYield (locatedYield (leftPlacement (openAccount unresolved))))))) **
      ( registrationYieldTag (index' (componentProgram (fiberComponent (parentFiberAtYield (locatedYield (leftPlacement (openAccount unresolved)))))) p) =
          Just (yieldTag (locatedYield (leftPlacement (openAccount unresolved)))),
        registrationYieldTag (index' (componentProgram (fiberComponent (parentFiberAtYield (locatedYield (leftPlacement (openAccount unresolved)))))) q) =
          Just (yieldTag (locatedYield (rightPlacement (openAccount unresolved)))), Not (p = q)))
l3r8OpenStaticPositions unresolved = case openParentProgram unresolved of
  Nothing => Nothing
  Just same => Just (l3r7SharedProgramTagPositions (locatedYield (leftPlacement (openAccount unresolved)))
    (locatedYield (rightPlacement (openAccount unresolved))) same (openTagsDiffer unresolved))
