module DGamma.CP5ExactEndpointEffects

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ExactActivePrograms
import DGamma.CP5ExactGuardLegal
import DGamma.CP5ExactOwnerComparison
import DGamma.CP5ExactOwnerWords
import DGamma.CP5ExactPhysicalInventory
import DGamma.CP5ExactPhysicalPrograms
import DGamma.CP5ExactPhysicalWords
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.Effects
import DGamma.Metatheory
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Exact ≈ at the two original reached endpoints, under the accepted
||| Lemma-56 name map. The two realizations describe the same paper state
||| in their respective owner coordinates; only the common native origin
||| is encoded in advance. No observation of either endpoint is assumed.
export
0 theorem73ExactOriginalEffects :
  {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) -> {protocol : RegistrationProtocol key value world error} ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> ExactSupportInputs protocol inputs ->
  {sl, sr : name -> Type} ->
  {el : (actor : name) -> sl actor -> EffFn gamma} -> {er : (actor : name) -> sr actor -> EffFn gamma} ->
  (ml : ExactPhysicalRealization ne ke left sl el) -> (mr : ExactPhysicalRealization ne ke right sr er) ->
  (obsL : ExactPhysicalObservation ml) -> (obsR : ExactPhysicalObservation mr) ->
  ExactIteratorPairwise name gamma sl el -> ExactIteratorPairwise name gamma sr er ->
  ExactCursorCompatible (currentNameBijection (endpointRenaming inputs)) ml mr ->
  encodePhysical ml initial = encodePhysical mr initial ->
  ((g : gamma) -> L3R64MappedProjectedCut (currentNameBijection (endpointRenaming inputs)) (observePhysical obsL g) (observePhysical obsR g)) ->
  L3R64MappedProjectedCut (currentNameBijection (endpointRenaming inputs))
    (projectEffectState @{ne} finalL) (projectEffectState @{ne} finalR)
theorem73ExactOriginalEffects {ne} {ke} {initial} {finalL} {finalR} left right inputs cap {sl} {sr} {el} {er}
    ml mr obsL obsR lawsL lawsR coherent start coordinates =
  case exactOriginalInventory ne ke left (exactStartEmpty cap) (exactAlignedL cap) ml obsL lawsL of
    (wl ** (il, reachedL)) => case exactOriginalInventory ne ke right (exactStartEmpty cap) (exactAlignedR cap) mr obsR lawsR of
      (wr ** (ir, reachedR)) => case exactFoldPhysicalPrefix ml lawsL (prefixPlan il) of
        (witnessedL, readL) => case exactFoldPhysicalPrefix mr lawsR (prefixPlan ir) of
          (witnessedR, readR) =>
            let 0 same = exactCompareOwnerWords ne (currentNameBijection (endpointRenaming inputs)) lawsL lawsR
                  (map (exactPhysicalLetter {stage = sl} (encodePhysical ml) (stageAtPhysical ml)) wl)
                  (map (exactPhysicalLetter {stage = sr} (encodePhysical mr) (stageAtPhysical mr)) wr) witnessedL
                  (replace {p = WitnessedLetters er (map (exactPhysicalLetter {stage = sr} (encodePhysical mr) (stageAtPhysical mr)) wr)} (sym start) witnessedR)
                  (exactOriginalPrograms inputs cap ml mr coherent il ir)
                0 ends = trans (sym readL) (trans same (trans (cong (runExactLetters er
                  (map (exactPhysicalLetter {stage = sr} (encodePhysical mr) (stageAtPhysical mr)) wr)) start) readR))
                0 fromL = observeReached obsL reachedL
                0 fromR = observeReached obsR reachedR
                0 mapped = coordinates (encodePhysical ml finalL) in
              MkL3R64MappedProjectedCut
                (trans (ambientExact fromL) (trans (cutAmbient mapped)
                  (trans (cong (effectAmbient . observePhysical obsR) ends) (sym (ambientExact fromR)))))
                (\actor => trans (tablesExact fromL actor) (trans (cutRows mapped actor)
                  (trans (cong (\g => bindings (effectTables (observePhysical obsR g)
                    (renameForward (currentNameBijection (endpointRenaming inputs)) actor))) ends)
                    (sym (tablesExact fromR (renameForward (currentNameBijection (endpointRenaming inputs)) actor))))))
