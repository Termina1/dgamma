module DGamma.CP5L3R21RetainedChosenScope

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R18ChosenEndpoint
import DGamma.CP5L3R18ClosingRow
import DGamma.CP5L3R21FixedMaps
import DGamma.CP5L3R21InputTreeReadback
import DGamma.CP5L3R21NoDiscardChosenScope
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R21SameInputs
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| On the real retained same-inputs control, the chosen prototype can
||| never change either fixed image: its closing-born scope has no rows.
||| This does not claim existence of the chosen result.
public export
0 l3r21RetainedChosenScope :
  (result : L3R18ChosenEndpoint (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst l3r21SameInputs)) ->
  (actor : Nat) ->
  ( renameForward (chosen result) actor = renameForward (fst l3r21FixedMaps) actor,
    renameBackward (chosen result) actor = renameBackward (fst l3r21FixedMaps) actor )
l3r21RetainedChosenScope result actor = keep (DPair.fst l3r21SameInputs)
  (snd (DPair.snd l3r21SameInputs)) (fst (snd (snd l3r21InputTreeReadback)))
  (snd (snd (snd l3r21InputTreeReadback))) result actor
  where
    0 keep :
      (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search)
        (DPair.fst (DPair.snd (l3r21RetainedReach False))) (DPair.fst (DPair.snd (l3r21RetainedReach True)))) ->
      (0 fixed : currentNameBijection (endpointRenaming inputs) = fst l3r21FixedMaps) ->
      (0 noLeft : leftDeletedGenerations (generatedRegistrationTree inputs) = []) ->
      (0 noRight : rightDeletedGenerations (generatedRegistrationTree inputs) = []) ->
      (result : L3R18ChosenEndpoint (the (DecEq Nat) %search) (the (DecEq Void) %search) inputs) ->
      (at : Nat) ->
      ( renameForward (chosen result) at = renameForward (fst l3r21FixedMaps) at,
        renameBackward (chosen result) at = renameBackward (fst l3r21FixedMaps) at )
    keep inputs fixed noLeft noRight result at =
      case l3r21NoDiscardChosenScope {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        {nameEq = the (DecEq Nat) %search} {keyEq = the (DecEq Void) %search}
        {left = DPair.fst (DPair.snd (l3r21RetainedReach False))} {right = DPair.fst (DPair.snd (l3r21RetainedReach True))}
        {inputs} noLeft noRight result at of
          (forward, backward) => (trans forward (cong (\raw => renameForward raw at) fixed),
            trans backward (cong (\raw => renameBackward raw at) fixed))
