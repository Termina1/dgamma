module DGamma.R233RepairedLayout

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ReachedDecompositionSpike
import DGamma.Section3Example
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionBlocks
import DGamma.R213TwoProvisionSanction
import DGamma.R214bPairClosed
import DGamma.R220BATrajectory
import DGamma.R221BABlockShape
import DGamma.R221BABlockFirst
import DGamma.R221BABlockSecond
import DGamma.R221BABlockFields
import DGamma.R222MacroAdjacentLayout
import DGamma.R232RepairedCut
import DGamma.R232RepairPositiveRead
import DGamma.R233WindowGeometry
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The unchanged left member of the repaired selector still owns the
||| original [2,10) native interval, including its opening edge.
export
0 r233SourceLeftCuts :
  (transitionCount (traceBeforeBlock r213PairLeftBlock) = 2,
   actorBlockTransitionCount r213PairLeftBlock = 8)
r233SourceLeftCuts = (Refl, Refl)

||| The BA final selected window ends at the end of the actual BA trace.
export
0 r233ReachedLeftSuffix : transitionCount (traceAfterBlock r221BABlock4) = 0
r233ReachedLeftSuffix = Refl

||| Same cut and same physical prefix, not merely the same action word.
||| Read the already witnessed BA prefix at its actual selected opening.
export
0 r233SharedOpeningPrefix :
  the (cut : SystemState Nat ToyKey ToyValue ToyRuntime String ** Transitions (r213PairCut 0) cut)
    (blockPreStart r213PairLeftBlock ** traceBeforeBlock r213PairLeftBlock) =
    (blockPreStart r221BABlock0 ** traceBeforeBlock r221BABlock0)
r233SharedOpeningPrefix = sym r220CommonPrefix

||| Actual physical order and empty intervening tape in the BA trajectory.
||| Use the two native windows, without comparing decomposition witnesses.
export
0 r233BAAdjacent :
  (ordered : BlockBefore Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
    (the (DecEq ToyKey) %search) (licensedTrace (DPair.snd r220BAPlan)) 0 4 r221BABlock0 r221BABlock4 **
    transitionCount (betweenBlocks ordered) = 0)
r233BAAdjacent = (MkBlockBefore NoTransitions Refl ** Refl)

||| A complete two-window layout at the R232 repaired safety-selected AB
||| pair and the exact native BA witnesses. All four backward laws are
||| derived by the inverse of the actual R220 coordinate bijection.
export
0 r233RepairedLayout :
  MacroAdjacentLayout Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    (decomposedBlock repairedCutDecomposition 4 (safetyLeftInOrder repairedCutSafety))
    (decomposedBlock repairedCutDecomposition 0 (safetyRightInOrder repairedCutSafety))
    r221BABlock0 r221BABlock4 r220PositionSwap
r233RepairedLayout = r233LayoutFromCuts r213PairLeftBlock repairedRightBlock r221BABlock0 r221BABlock4
  (safetyBlocksOrdered repairedCutSafety) (DPair.fst r233BAAdjacent)
  (safetyBlocksAdjacent repairedCutSafety) (DPair.snd r233BAAdjacent)
  r233SharedOpeningPrefix r233SourceLeftCuts
  (Builtin.fst (Builtin.snd (Builtin.snd r221BABlockPositions)),
   cong S (Builtin.snd (Builtin.snd (Builtin.snd r221BABlockPositions))))
  (Builtin.fst (Builtin.snd (Builtin.snd (Builtin.snd repairedRightNativeRead))),
   Builtin.fst (Builtin.snd (Builtin.snd (Builtin.snd (Builtin.snd repairedRightNativeRead)))))
  (trans (Builtin.snd (Builtin.snd (Builtin.snd (Builtin.snd (Builtin.snd repairedRightNativeRead)))))
    (sym r233ReachedLeftSuffix)) repairedRightPositionLaw
