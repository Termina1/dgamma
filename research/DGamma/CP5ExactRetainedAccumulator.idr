module DGamma.CP5ExactRetainedAccumulator

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.CP5ExactGuardLegal
import DGamma.CP5ExactOwnerUndo
import DGamma.CP5ExactOwnerWords
import DGamma.CP5ExactPhysicalInventory
import DGamma.CP5ExactPhysicalPrograms
import DGamma.CP5ExactPhysicalUndo
import DGamma.CP5ExactPhysicalWords
import DGamma.CP5ExactUndoReadback
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.CP5L3R61CapturedBlock
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R62ActorAt
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R62ProgramAt

import DGamma.CP5L3R64ActiveSelectionProgram
import DGamma.CP5L3R65ActiveRow
import DGamma.Effects
import DGamma.Metatheory
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the already captured block at the queried Active row, including
||| for an empty program. The inventory never projects a guessed history.
0 activeCaptured : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, last : SystemState name key value world error} ->
  {whole : Transitions first last} -> {0 actor : name} -> {selected : List (L3R61Forward whole)} ->
  (row : L3R65ActiveRow ne last actor) -> L3R62ActorAt ne ke actor whole whole selected ->
  (opening : Nat ** cut : SystemState name key value world error **
    L3R61CapturedBlock ne ke actor whole opening (activeComponent row) last cut id (activeUndo row) selected)
activeCaptured {ne} {last} {actor} (MkL3R65ActiveRow component parent bit table undo view found)
    (L3R62Off _ _ _ _ _ absent) = absurd (trans (sym absent)
      (installedAtFound ne actor last (MkFiber component parent bit table (Active undo view)) found))
activeCaptured {actor} (MkL3R65ActiveRow component parent bit table undo view found)
    (L3R62On _ _ _ _ _ {component = actual} {parent = p} {bit = b} {table = t} {undo = u} {life}
      physical program stamped block) =
  case justInjective (trans (sym physical) found) of
    Refl => case program of
      L3R62Active _ _ _ => (locatedActionOrdinal (episodeBegin stamped) ** actionAfterState (episodeBegin stamped) ** block)

||| Pointwise readback of stored local inputs. A probe embedding is needed
||| only for an actual Active owner, including its declared owned shape.
||| The two models decode the same paper Γ in their Lemma-56 coordinates.
public export
record ExactPairedUndo {name, key, world, error, gamma : Type} {value : key -> Type}
  {ne : DecEq name} {ke : DecEq key} {initial, finalL, finalR : SystemState name key value world error}
  {left : Transitions initial finalL} {right : Transitions initial finalR} {sl, sr : name -> Type}
  {el : (actor : name) -> sl actor -> EffFn gamma} {er : (actor : name) -> sr actor -> EffFn gamma}
  (rho : NameBijection name) (ml : ExactPhysicalRealization ne ke left sl el) (mr : ExactPhysicalRealization ne ke right sr er) where
  constructor MkExactPairedUndo
  0 undoReadbackL : ExactUndoReadback ml
  0 undoReadbackR : ExactUndoReadback mr
  0 undoCursorPair : ExactUndoCursorCompatible rho ml mr
  0 undoCoordinates : (actor : name) -> (p : CoeffectSpec key) -> (g : gamma) ->
    normalizeLocal @{ke} p (decodeUndoLocal undoReadbackL actor p g) =
    normalizeLocal @{ke} p (decodeUndoLocal undoReadbackR (renameForward rho actor) p g)
  0 undoProbe : (actor : name) -> (row : L3R65ActiveRow ne finalL actor) ->
    (input : LocalState key value world (componentProvisions (activeComponent row))) ->
    (g : gamma ** normalizeLocal @{ke} (componentProvisions (activeComponent row))
      (decodeUndoLocal undoReadbackL actor (componentProvisions (activeComponent row)) g) =
      normalizeLocal @{ke} (componentProvisions (activeComponent row)) input)

0 observedNonemptyUndo :
  {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, last : SystemState name key value world error} ->
  {whole : Transitions first last} -> {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  {model : ExactPhysicalRealization ne ke whole stage effect} -> (readback : ExactUndoReadback model) ->
  {0 actor : name} -> {0 opening : Nat} -> {0 component : Component key value world error} ->
  {0 terminal, cut : SystemState name key value world error} -> {0 head : L3R61Forward whole} -> {0 tail : List (L3R61Forward whole)} ->
  {0 stored : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  L3R61CapturedBlock ne ke actor whole opening component terminal cut id stored (head :: tail) ->
  (input : LocalState key value world (componentProvisions component)) -> (g : gamma) ->
  normalizeLocal @{ke} (componentProvisions component) (decodeUndoLocal readback actor (componentProvisions component) g) =
    normalizeLocal @{ke} (componentProvisions component) input ->
  stored input = normalizeLocal @{ke} (componentProvisions component)
    (decodeUndoLocal readback actor (componentProvisions component)
      (undoExactLetters effect (map (exactPhysicalLetter (encodePhysical model) (stageAtPhysical model)) (head :: tail)) g))
observedNonemptyUndo {stored} readback block input g atInput = trans (sym (nonemptyCaptureInput block input))
  (trans (cong stored (sym atInput)) (exactCapturedUndoReadback readback block g))

0 compareCaptures :
  {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} -> {sl, sr : name -> Type} ->
  {el : (actor : name) -> sl actor -> EffFn gamma} -> {er : (actor : name) -> sr actor -> EffFn gamma} ->
  {rho : NameBijection name} -> {ml : ExactPhysicalRealization ne ke left sl el} -> {mr : ExactPhysicalRealization ne ke right sr er} ->
  (faithful : ExactPairedUndo rho ml mr) -> {0 actor : name} ->
  (rowL : L3R65ActiveRow ne finalL actor) ->
  {0 openingL, openingR : Nat} -> {0 cutL, cutR : SystemState name key value world error} ->
  {0 selectedL : List (L3R61Forward left)} -> {0 selectedR : List (L3R61Forward right)} -> {0 s : gamma} ->
  {0 uR : LocalState key value world (componentProvisions (activeComponent rowL)) ->
    LocalState key value world (componentProvisions (activeComponent rowL))} ->
  L3R61CapturedBlock ne ke actor left openingL (activeComponent rowL) finalL cutL id (activeUndo rowL) selectedL ->
  L3R61CapturedBlock ne ke (renameForward rho actor) right openingR (activeComponent rowL) finalR cutR id uR selectedR ->
  ExactPaperProgram el er
    (map (exactPhysicalLetter (encodePhysical ml) (stageAtPhysical ml)) selectedL)
    (map (exactPhysicalLetter (encodePhysical mr) (stageAtPhysical mr)) selectedR) ->
  WitnessedLetters el (map (exactPhysicalLetter (encodePhysical ml) (stageAtPhysical ml)) selectedL) s ->
  WitnessedLetters er (map (exactPhysicalLetter (encodePhysical mr) (stageAtPhysical mr)) selectedR) s ->
  AccumulatorRelated (activeUndo rowL) uR
compareCaptures faithful (MkL3R65ActiveRow _ _ _ _ _ _ _) (L3R61CapturedDone _ _ _ _ _ _ _ _) (L3R61CapturedDone _ _ _ _ _ _ _ _)
    EndExactProgram _ _ input = localStateRuntimeReflexive input
compareCaptures {ke} {ml} {el} faithful {actor} rowL {selectedL = firstL :: restL} {selectedR = firstR :: restR}
    captureL captureR program pathL pathR input = case undoProbe faithful actor rowL input of
  (probe ** fromL) => sameOutput (trans (observedNonemptyUndo (undoReadbackL faithful) captureL input probe fromL)
    (trans (cong (normalizeLocal @{ke} (componentProvisions (activeComponent rowL)) .
        decodeUndoLocal (undoReadbackL faithful) actor (componentProvisions (activeComponent rowL)))
      (exactUndoProgramsAgree program pathL pathR probe))
      (trans (undoCoordinates faithful actor (componentProvisions (activeComponent rowL)) _)
        (sym (observedNonemptyUndo (undoReadbackR faithful) captureR input probe
          (trans (sym (undoCoordinates faithful actor (componentProvisions (activeComponent rowL)) probe)) fromL))))))
  where
    0 sameOutput : {0 a, b : LocalState key value world (componentProvisions (activeComponent rowL))} ->
      a = b -> LocalStateRuntimeRelated a b
    sameOutput {a} Refl = localStateRuntimeReflexive a

0 observedOwnerFirst :
  {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, last : SystemState name key value world error} ->
  {whole : Transitions first last} -> {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (model : ExactPhysicalRealization ne ke whole stage effect) -> ExactIteratorPairwise name gamma stage effect ->
  {0 actor : name} -> {0 word, selected, complement : List (L3R61Forward whole)} -> {0 s : gamma} ->
  L3R61Partition actor word selected complement ->
  WitnessedLetters effect (map (exactPhysicalLetter (encodePhysical model) (stageAtPhysical model)) word) s ->
  WitnessedLetters effect (map (exactPhysicalLetter (encodePhysical model) (stageAtPhysical model)) selected) s
observedOwnerFirst {effect} model laws {selected} partitioned path = fst $
  exactSplitWitnessed effect (map (exactPhysicalLetter (encodePhysical model) (stageAtPhysical model)) selected)
    (exactGroupOwnerFirst effect laws (exactPhysicalPartition (encodePhysical model) (stageAtPhysical model) partitioned) path)

||| The paired actual Active queries have pointwise equal stored controls.
||| We only move words in Γ, while both capture blocks come from their real
||| original tape inventories, including their literal opening and final row.
export
0 exactRetainedAccumulator :
  {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} -> {sl, sr : name -> Type} ->
  {el : (actor : name) -> sl actor -> EffFn gamma} -> {er : (actor : name) -> sr actor -> EffFn gamma} ->
  (rho : NameBijection name) -> (ml : ExactPhysicalRealization ne ke left sl el) -> (mr : ExactPhysicalRealization ne ke right sr er) ->
  ExactIteratorPairwise name gamma sl el -> ExactIteratorPairwise name gamma sr er ->
  ExactCursorCompatible rho ml mr -> ExactPairedUndo rho ml mr -> encodePhysical ml initial = encodePhysical mr initial ->
  bindings (registry initial) = [] ->
  AlignedTransitions name key world error value ne ke left -> AlignedTransitions name key world error value ne ke right ->
  {wl : List (L3R61Forward left)} -> {wr : List (L3R61Forward right)} ->
  L3R62Inventory ne ke left left wl -> L3R62Inventory ne ke right right wr ->
  (actor : name) -> {0 component : Component key value world error} -> {0 pL, pR : Parent name} -> {0 bL, bR : Bool} ->
  {0 tL, tR : OwnedTable key value (componentProvisions component)} ->
  {0 uL, uR : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {0 vL, vR : View name (dependencies (componentDependencies component))} ->
  lookupFiber @{ne} actor (registry finalL) = Just (MkFiber component pL bL tL (Active uL vL)) ->
  lookupFiber @{ne} (renameForward rho actor) (registry finalR) = Just (MkFiber component pR bR tR (Active uR vR)) ->
  AccumulatorRelated uL uR
exactRetainedAccumulator {ne} {ke} {er} rho ml mr lawsL lawsR compatible faithful start empty alignedL alignedR
    invL invR actor {component} {pL} {pR} {bL} {bR} {tL} {tR} {uL} {uR} {vL} {vR} foundL foundR =
  case actorInventory invL actor of
    (selectedL ** _ ** (partL, actualL)) => case actorInventory invR (renameForward rho actor) of
      (selectedR ** _ ** (partR, actualR)) =>
        case activeCaptured (MkL3R65ActiveRow component pL bL tL uL vL foundL) actualL of
          (_ ** _ ** captureL) => case activeCaptured (MkL3R65ActiveRow component pR bR tR uR vR foundR) actualR of
            (_ ** _ ** captureR) => compareCaptures faithful (MkL3R65ActiveRow component pL bL tL uL vL foundL) captureL captureR
              (exactPhysicalProgramsAt rho ml mr compatible (undoCursorPair faithful) actor
                (l3r64ActiveSelectionProgram ne ke actor empty alignedL invL partL foundL)
                (l3r64ActiveSelectionProgram ne ke (renameForward rho actor) empty alignedR invR partR foundR))
              (observedOwnerFirst ml lawsL partL (fst (exactFoldPhysicalPrefix ml lawsL (prefixPlan invL))))
              (replace {p = WitnessedLetters er (map (exactPhysicalLetter (encodePhysical mr) (stageAtPhysical mr)) selectedR)} (sym start)
                (observedOwnerFirst mr lawsR partR (fst (exactFoldPhysicalPrefix mr lawsR (prefixPlan invR)))))
