module DGamma.CP5ExactActivePrograms

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AcceptedSupportTruthSpike
import DGamma.CP5AllSupportedMetadataSpike
import DGamma.CP5ExactGuardLegal
import DGamma.CP5ExactOwnerComparison
import DGamma.CP5ExactOwnerWords
import DGamma.CP5ExactPhysicalPrograms
import DGamma.CP5ExactPhysicalWords
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5L3R46ReachedSupportActive
import DGamma.CP5L3R47ActiveAtLookup
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R62ActorAt
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R63QuietSelected
import DGamma.CP5L3R64ActiveSelectionProgram
import DGamma.CP5L3R64ProgramWord
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Effects
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Structural inputs of the order-free theorem. Lemma 70 computes the
||| support on each original independently of the exact effect argument.
public export
record ExactSupportInputs
  {name, key, world, error : Type} {value : key -> Type}
  {ne : DecEq name} {ke : DecEq key}
  {initial, finalL, finalR : SystemState name key value world error}
  {left : Transitions initial finalL} {right : Transitions initial finalR}
  (protocol : RegistrationProtocol key value world error)
  (inputs : SameOrchestrationModuloGenerated ne ke left right) where
  constructor MkExactSupportInputs
  0 exactAlignedL : AlignedTransitions name key world error value ne ke left
  0 exactAlignedR : AlignedTransitions name key world error value ne ke right
  0 exactDisciplineL : RegistrationDiscipline protocol ne left
  0 exactDisciplineR : RegistrationDiscipline protocol ne right
  0 exactStartWellFormed : registryWellFormed @{ne} @{ke} initial = True
  0 exactStartEmpty : bindings (registry initial) = []
  0 exactEndQuietL : quiet @{ne} @{ke} finalL = True
  0 exactEndQuietR : quiet @{ne} @{ke} finalR = True
  0 exactNoFailureL : noFailedFibers finalL = True
  0 exactNoFailureR : noFailedFibers finalR = True
  0 exactProvisionL : TraceComponentsTotal ne ke left
  0 exactProvisionR : TraceComponentsTotal ne ke right
  0 exactUniqueL : UniqueRawNameInsertions name key world error value ne ke left
  0 exactUniqueR : UniqueRawNameInsertions name key world error value ne ke right
  0 exactA9 : GeneratedOrchestrationPaired name key world error value ne left right (generatedGenerationBijection inputs)

0 sameSupportL : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} -> {protocol : RegistrationProtocol key value world error} ->
  {inputs : SameOrchestrationModuloGenerated ne ke left right} -> ExactSupportInputs protocol inputs -> SupportMatchesActive ne ke finalL
sameSupportL {ne} {ke} {initial} {finalL} {left} {protocol} cap =
  l3r46ReachedSupportActive ne ke protocol finalL
    (MkReachedFromEmpty initial left (exactAlignedL cap) (exactStartEmpty cap) (exactStartWellFormed cap))
    (exactDisciplineL cap) (exactEndQuietL cap) (exactNoFailureL cap) (exactProvisionL cap)

0 sameSupportR : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} -> {protocol : RegistrationProtocol key value world error} ->
  {inputs : SameOrchestrationModuloGenerated ne ke left right} -> ExactSupportInputs protocol inputs -> SupportMatchesActive ne ke finalR
sameSupportR {ne} {ke} {initial} {finalR} {right} {protocol} cap =
  l3r46ReachedSupportActive ne ke protocol finalR
    (MkReachedFromEmpty initial right (exactAlignedR cap) (exactStartEmpty cap) (exactStartWellFormed cap))
    (exactDisciplineR cap) (exactEndQuietR cap) (exactNoFailureR cap) (exactProvisionR cap)

0 exactActiveCell : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (s : SystemState name key value world error) -> (actor : name) ->
  (fiber : Fiber name key value world error) -> lookupFiber @{ne} actor (registry s) = Just fiber ->
  isActive (fiberLifecycle fiber) = True -> (row : L3R65ActiveRow ne s actor ** activeComponent row = fiberComponent fiber)
exactActiveCell _ _ _ (MkFiber component parent bit table (Active undo view)) found _ =
  (MkL3R65ActiveRow component parent bit table undo view found ** Refl)
exactActiveCell _ _ _ (MkFiber _ _ _ _ (Inactive _)) _ Refl impossible
exactActiveCell _ _ _ (MkFiber _ _ _ _ (Reloading _ _ _)) _ Refl impossible
exactActiveCell _ _ _ (MkFiber _ _ _ _ (Unloading _ _ _)) _ Refl impossible

||| Recover matching Active rows and literal components from the actual
||| generation witness. Neither row's table or accumulator is compared.
export
0 exactActivePeerR : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} -> {protocol : RegistrationProtocol key value world error} ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> ExactSupportInputs protocol inputs ->
  (actor : name) -> (row : L3R65ActiveRow ne finalL actor) ->
  (peer : L3R65ActiveRow ne finalR (renameForward (currentNameBijection (endpointRenaming inputs)) actor) **
    activeComponent peer = activeComponent row)
exactActivePeerR {name} {key} {world} {error} {value} {ne} {ke} {finalL} {finalR} {left} {right} {protocol} inputs cap actor
    (MkL3R65ActiveRow component parent bit table undo view found) =
  case acceptedAllSupportedMetadataForward name key world error value ne ke protocol left right inputs
    (exactAlignedL cap) (exactAlignedR cap) (exactDisciplineL cap) (exactStartEmpty cap)
    (exactUniqueL cap) (exactUniqueR cap) actor (MkFiber component parent bit table (Active undo view)) found supported of
    (fiber ** (seen, sameComp, _)) => case exactActiveCell ne finalR
      (renameForward (currentNameBijection (endpointRenaming inputs)) actor) fiber seen
      (trans (sym (l3r47ActiveAtLookup ne finalR (renameForward (currentNameBijection (endpointRenaming inputs)) actor) fiber seen))
        (trans (sym (sameSupportR cap (renameForward (currentNameBijection (endpointRenaming inputs)) actor)))
          (acceptedSupportedTruthForwardPaired name key world error value ne ke protocol left right inputs (exactA9 cap)
            (exactAlignedL cap) (exactAlignedR cap) (exactDisciplineL cap) (exactStartEmpty cap) (exactUniqueL cap) (exactUniqueR cap) actor supported))) of
      (peer ** readComp) => (peer ** trans readComp sameComp)
  where
    0 supported : isSupported @{ne} @{ke} actor finalL = True
    supported = trans (sameSupportL cap actor)
      (l3r47ActiveAtLookup ne finalL actor (MkFiber component parent bit table (Active undo view)) found)

export
0 exactActivePeerL : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} -> {protocol : RegistrationProtocol key value world error} ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> ExactSupportInputs protocol inputs ->
  (actor : name) -> (row : L3R65ActiveRow ne finalR actor) ->
  (peer : L3R65ActiveRow ne finalL (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) **
    activeComponent peer = activeComponent row)
exactActivePeerL {name} {key} {world} {error} {value} {ne} {ke} {finalL} {finalR} {left} {right} {protocol} inputs cap actor
    (MkL3R65ActiveRow component parent bit table undo view found) =
  case acceptedAllSupportedMetadataBackward name key world error value ne ke protocol left right inputs
    (exactAlignedL cap) (exactAlignedR cap) (exactDisciplineR cap) (exactStartEmpty cap)
    (exactUniqueL cap) (exactUniqueR cap) actor (MkFiber component parent bit table (Active undo view)) found supported of
    (fiber ** (seen, sameComp, _)) => case exactActiveCell ne finalL
      (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) fiber seen
      (trans (sym (l3r47ActiveAtLookup ne finalL (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) fiber seen))
        (trans (sym (sameSupportL cap (renameBackward (currentNameBijection (endpointRenaming inputs)) actor)))
          (acceptedSupportedTruthBackwardPaired name key world error value ne ke protocol left right inputs (exactA9 cap)
            (exactAlignedL cap) (exactAlignedR cap) (exactDisciplineR cap) (exactStartEmpty cap) (exactUniqueL cap) (exactUniqueR cap) actor supported))) of
      (peer ** readComp) => (peer ** trans readComp sameComp)
  where
    0 supported : isSupported @{ne} @{ke} actor finalR = True
    supported = trans (sameSupportR cap actor)
      (l3r47ActiveAtLookup ne finalR actor (MkFiber component parent bit table (Active undo view)) found)

0 quietSelectionRow : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {initial, final : SystemState name key value world error} -> {whole : Transitions initial final} ->
  {head : L3R61Forward whole} -> {tail : List (L3R61Forward whole)} ->
  quiet @{ne} @{ke} final = True -> L3R62ActorAt ne ke actor whole whole (head :: tail) -> L3R65ActiveRow ne final actor
quietSelectionRow ne ke actor settled at =
  case l3r63QuietSelected ne ke actor settled Here at of
    (component ** parent ** bit ** table ** view ** undo ** _ ** (found, _, _, _)) => MkL3R65ActiveRow component parent bit table undo view found

0 reindexActiveRow : {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} ->
  {s : SystemState name key value world error} -> {a, b : name} -> a = b -> (row : L3R65ActiveRow ne s a) ->
  (moved : L3R65ActiveRow ne s b ** activeComponent moved = activeComponent row)
reindexActiveRow Refl row = (row ** Refl)

||| Derive per-owner agreement by reading the actual quiet Active rows
||| and their programs. A nonempty survivor on either side suffices;
||| no supplied correspondence of endpoint rows or episode words is used.
export
0 exactOriginalPrograms :
  {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} -> {protocol : RegistrationProtocol key value world error} ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> ExactSupportInputs protocol inputs ->
  {sl, sr : name -> Type} ->
  {el : (actor : name) -> sl actor -> EffFn gamma} -> {er : (actor : name) -> sr actor -> EffFn gamma} ->
  (ml : ExactPhysicalRealization ne ke left sl el) -> (mr : ExactPhysicalRealization ne ke right sr er) ->
  ExactCursorCompatible (currentNameBijection (endpointRenaming inputs)) ml mr ->
  {wl : List (L3R61Forward left)} -> {wr : List (L3R61Forward right)} ->
  L3R62Inventory ne ke left left wl -> L3R62Inventory ne ke right right wr ->
  ExactOwnerAgreement ne (currentNameBijection (endpointRenaming inputs)) el er
    (map (exactPhysicalLetter {stage = sl} (encodePhysical ml) (stageAtPhysical ml)) wl)
    (map (exactPhysicalLetter {stage = sr} (encodePhysical mr) (stageAtPhysical mr)) wr)
exactOriginalPrograms {ne} {ke} {finalL} {finalR} {left} {right} inputs cap {sl} {sr} {el} {er} ml mr coherent {wl} {wr} il ir actor =
  case actorInventory il actor of
    (ol ** cl ** (partL, ownerL)) => case actorInventory ir (renameForward (currentNameBijection (endpointRenaming inputs)) actor) of
      (orR ** cr ** (partR, ownerR)) =>
        combine ol orR partL partR ownerL ownerR
  where
    0 compareSelected : {ol : List (L3R61Forward left)} -> {orR : List (L3R61Forward right)} ->
      {cl : List (L3R61Forward left)} -> {cr : List (L3R61Forward right)} ->
      L3R61Partition actor wl ol cl -> L3R61Partition (renameForward (currentNameBijection (endpointRenaming inputs)) actor) wr orR cr ->
      (rowL : L3R65ActiveRow ne finalL actor) ->
      (rowR : L3R65ActiveRow ne finalR (renameForward (currentNameBijection (endpointRenaming inputs)) actor)) ->
      activeComponent rowR = activeComponent rowL ->
      (length (map (exactPhysicalLetter {stage = sl} (encodePhysical ml) (stageAtPhysical ml)) ol) =
        length (map (exactPhysicalLetter {stage = sr} (encodePhysical mr) (stageAtPhysical mr)) orR),
       (s : gamma) -> runExactLetters el (map (exactPhysicalLetter {stage = sl} (encodePhysical ml) (stageAtPhysical ml)) ol) s =
        runExactLetters er (map (exactPhysicalLetter {stage = sr} (encodePhysical mr) (stageAtPhysical mr)) orR) s)
    compareSelected partL partR rowL rowR same =
      exactPhysicalProgramEffects (currentNameBijection (endpointRenaming inputs)) ml mr coherent actor
        (l3r64ActiveSelectionProgram ne ke actor (exactStartEmpty cap) (exactAlignedL cap) il partL (activeLookup rowL))
        (replace {p = \component => L3R64ProgramWord ne ke (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
           component (componentProgram component) [] orR} same
           (l3r64ActiveSelectionProgram ne ke (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
             (exactStartEmpty cap) (exactAlignedR cap) ir partR (activeLookup rowR)))

    0 combine : (ol : List (L3R61Forward left)) -> (orR : List (L3R61Forward right)) ->
      {cl : List (L3R61Forward left)} -> {cr : List (L3R61Forward right)} ->
      L3R61Partition actor wl ol cl -> L3R61Partition (renameForward (currentNameBijection (endpointRenaming inputs)) actor) wr orR cr ->
      L3R62ActorAt ne ke actor left left ol ->
      L3R62ActorAt ne ke (renameForward (currentNameBijection (endpointRenaming inputs)) actor) right right orR ->
      ExactOwnerAgreementAt ne (currentNameBijection (endpointRenaming inputs)) el er
        (map (exactPhysicalLetter {stage = sl} (encodePhysical ml) (stageAtPhysical ml)) wl)
        (map (exactPhysicalLetter {stage = sr} (encodePhysical mr) (stageAtPhysical mr)) wr) actor
    combine ol orR partL partR ownerL ownerR =
      rewrite exactPhysicalSelection {stage = sl} ne actor (encodePhysical ml) (stageAtPhysical ml) {word = wl} {selected = ol} partL in
      rewrite exactPhysicalSelection {stage = sr} ne (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
        (encodePhysical mr) (stageAtPhysical mr) {word = wr} {selected = orR} partR in
      compareShapes ol orR partL partR ownerL ownerR
      where
        0 compareShapes : (ol : List (L3R61Forward left)) -> (orR : List (L3R61Forward right)) ->
          {cl : List (L3R61Forward left)} -> {cr : List (L3R61Forward right)} ->
          L3R61Partition actor wl ol cl -> L3R61Partition (renameForward (currentNameBijection (endpointRenaming inputs)) actor) wr orR cr ->
          L3R62ActorAt ne ke actor left left ol ->
          L3R62ActorAt ne ke (renameForward (currentNameBijection (endpointRenaming inputs)) actor) right right orR ->
          (length (map (exactPhysicalLetter {stage = sl} (encodePhysical ml) (stageAtPhysical ml)) ol) =
            length (map (exactPhysicalLetter {stage = sr} (encodePhysical mr) (stageAtPhysical mr)) orR),
           (s : gamma) -> runExactLetters el (map (exactPhysicalLetter {stage = sl} (encodePhysical ml) (stageAtPhysical ml)) ol) s =
            runExactLetters er (map (exactPhysicalLetter {stage = sr} (encodePhysical mr) (stageAtPhysical mr)) orR) s)
        compareShapes [] [] _ _ _ _ = (Refl, \_ => Refl)
        compareShapes (_ :: _) _ partL partR located _ =
          case quietSelectionRow ne ke actor (exactEndQuietL cap) located of
            rowL => case exactActivePeerR inputs cap actor rowL of
              (rowR ** same) => compareSelected partL partR rowL rowR same
        compareShapes [] (_ :: _) partL partR _ located =
          case quietSelectionRow ne ke (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (exactEndQuietR cap) located of
            rowR => case exactActivePeerL inputs cap (renameForward (currentNameBijection (endpointRenaming inputs)) actor) rowR of
              (peer ** same) => case reindexActiveRow (renameLeftInverse (currentNameBijection (endpointRenaming inputs)) actor) peer of
                (rowL ** componentUnchanged) => compareSelected partL partR rowL rowR (trans (sym same) (sym componentUnchanged))
