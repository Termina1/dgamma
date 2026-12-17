module DGamma.CP5ExactActiveUndo

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ExactGuardLegal
import DGamma.CP5ExactNativeUndo
import DGamma.CP5ExactOwnerWords
import DGamma.CP5ExactPhysicalPrograms
import DGamma.CP5ExactPhysicalWords
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.CP5L3R61CapturedBlock
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R62ActorAt
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R62ProgramAt
import DGamma.CP5L3R64ActiveSelectionProgram
import DGamma.Effects
import DGamma.Metatheory
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

0 activeCaptureReadback : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, final : SystemState name key value world error} ->
  {whole : Transitions initial final} -> {actor : name} -> {component : Component key value world error} ->
  {parent : Parent name} -> {bit : Bool} -> {table : OwnedTable key value (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {selected : List (L3R61Forward whole)} -> L3R62ActorAt ne ke actor whole whole selected ->
  lookupFiber @{ne} actor (registry final) = Just (MkFiber component parent bit table (Active undo view)) ->
  (start : SystemState name key value world error ** opening : Nat **
    L3R61CapturedBlock ne ke actor whole opening component final start id undo selected)
activeCaptureReadback {ne} {final} {actor} {component} {parent} {bit} {table} {undo} {view}
    (L3R62Off _ _ _ _ _ off) found = void (uninhabited (trans (sym off)
      (installedAtFound ne actor final (MkFiber component parent bit table (Active undo view)) found)))
activeCaptureReadback (L3R62On _ _ _ _ _ seen program stamp block) found =
  case justInjective (trans (sym found) seen) of
    Refl => case program of
      L3R62Active _ _ _ => (actionAfterState (episodeBegin stamp) ** locatedActionOrdinal (episodeBegin stamp) ** block)

||| The actual Active accumulators agree after Lemma 56. This takes the
||| selected subwords to the common *paper* origin, so (19) compares every
||| captured inverse at every probe, not just probes from native schedules.
export
0 exactActiveUndoComparison :
  {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} -> {sl, sr : name -> Type} ->
  {el : (actor : name) -> sl actor -> EffFn gamma} -> {er : (actor : name) -> sr actor -> EffFn gamma} ->
  (rho : NameBijection name) -> (ml : ExactPhysicalRealization ne ke left sl el) -> (mr : ExactPhysicalRealization ne ke right sr er) ->
  (ol : ExactNativeUndoProjection ml) -> (orR : ExactNativeUndoProjection mr) ->
  ExactIteratorPairwise name gamma sl el -> ExactIteratorPairwise name gamma sr er ->
  ExactCursorCompatible rho ml mr -> ExactCursorUndoCompatible rho ml mr ->
  encodePhysical ml initial = encodePhysical mr initial ->
  (0 empty : bindings (registry initial) = []) -> AlignedTransitions name key world error value ne ke left ->
  AlignedTransitions name key world error value ne ke right ->
  {wl : List (L3R61Forward left)} -> {wr : List (L3R61Forward right)} ->
  L3R62Inventory ne ke left left wl -> L3R62Inventory ne ke right right wr ->
  (actor : name) -> {component : Component key value world error} ->
  {pl, pr : Parent name} -> {bl, br : Bool} -> {tl, tr : OwnedTable key value (componentProvisions component)} ->
  {vl, vr : View name (dependencies (componentDependencies component))} ->
  {ul, ur : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  lookupFiber @{ne} actor (registry finalL) = Just (MkFiber component pl bl tl (Active ul vl)) ->
  lookupFiber @{ne} (renameForward rho actor) (registry finalR) = Just (MkFiber component pr br tr (Active ur vr)) ->
  ((g : gamma) -> LocalStateRuntimeRelated (observeLocalUndo ol actor component g) (observeLocalUndo orR (renameForward rho actor) component g)) ->
  ((input : LocalState key value world (componentProvisions component)) ->
    (probe : gamma ** (LocalStateRuntimeRelated input (observeLocalUndo ol actor component probe),
      LocalStateRuntimeRelated input (observeLocalUndo orR (renameForward rho actor) component probe)))) ->
  AccumulatorRelated ul ur
exactActiveUndoComparison {ne} {ke} {initial} {finalL} {finalR} {left} {right} {sl} {sr} {el} {er}
    rho ml mr ol orR lawsL lawsR coherent inverseCoherent origin empty alignedL alignedR il ir actor
    {component} seenL seenR coordinates embed =
  case actorInventory il actor of
    (selectedL ** _ ** (partL, ownerL)) => case actorInventory ir (renameForward rho actor) of
      (selectedR ** _ ** (partR, ownerR)) => case activeCaptureReadback ownerL seenL of
        (_ ** _ ** blockL) => case activeCaptureReadback ownerR seenR of
          (_ ** _ ** blockR) =>
            applyOwnerWords partL partR blockL blockR
  where
    0 applyOwnerWords : {selectedL, complementL : List (L3R61Forward left)} -> {selectedR, complementR : List (L3R61Forward right)} ->
      {startL, startR : SystemState name key value world error} -> {openingL, openingR : Nat} ->
      L3R61Partition actor wl selectedL complementL -> L3R61Partition (renameForward rho actor) wr selectedR complementR ->
      L3R61CapturedBlock ne ke actor left openingL component finalL startL id ul selectedL ->
      L3R61CapturedBlock ne ke (renameForward rho actor) right openingR component finalR startR id ur selectedR ->
      AccumulatorRelated ul ur
    applyOwnerWords {selectedL} {selectedR} partL partR blockL blockR =
      case exactGroupOwnerFirst el lawsL (exactPhysicalPartition (encodePhysical ml) (stageAtPhysical ml) partL)
          (fst (exactFoldPhysicalPrefix ml lawsL (prefixPlan il))) of
        (groupedL, _) => case exactGroupOwnerFirst er lawsR (exactPhysicalPartition (encodePhysical mr) (stageAtPhysical mr) partR)
            (fst (exactFoldPhysicalPrefix mr lawsR (prefixPlan ir))) of
          (groupedR, _) =>
            let 0 wordL = l3r64ActiveSelectionProgram ne ke actor empty alignedL il partL seenL
                0 wordR = l3r64ActiveSelectionProgram ne ke (renameForward rho actor) empty alignedR ir partR seenR
                0 counts = fst (exactPhysicalProgramEffects rho ml mr coherent actor wordL wordR) in
              exactNativeUndoAgreement rho ml mr ol orR actor blockL blockR
                (trans (sym (lengthMap {f = exactPhysicalLetter {stage = sl} (encodePhysical ml) (stageAtPhysical ml)} selectedL))
                  (trans counts (lengthMap {f = exactPhysicalLetter {stage = sr} (encodePhysical mr) (stageAtPhysical mr)} selectedR)))
                (exactPhysicalProgramUndo rho ml mr coherent inverseCoherent actor wordL wordR
                  (fst (exactSplitWitnessed el (map (exactPhysicalLetter {stage = sl} (encodePhysical ml) (stageAtPhysical ml)) selectedL) groupedL))
                  (replace {p = WitnessedLetters er (map (exactPhysicalLetter {stage = sr} (encodePhysical mr) (stageAtPhysical mr)) selectedR)} (sym origin)
                    (fst (exactSplitWitnessed er (map (exactPhysicalLetter {stage = sr} (encodePhysical mr) (stageAtPhysical mr)) selectedR) groupedR))))
                coordinates embed
