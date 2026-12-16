module DGamma.CP5L3R68ClosingRawIff

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R37ProposedInput
import DGamma.CP5L3R67AtClosingBirths
import DGamma.CP5L3R67ClosingDemand
import DGamma.CP5L3R67SelectLeftBirths
import DGamma.CP5L3R67SelectRightBirths
import DGamma.CP5L3R67SelectedBirths
import DGamma.CP5L3R68AtClosingRaw
import DGamma.CP5L3R68ClosingRawDemand
import DGamma.CP5L3R68SelectedClosingRawIff
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Same R37 input, same query in each direction, and the same two closing
||| cuts in each conversion. Neither side of the equivalence is assumed.
public export
0 l3r68ClosingRawIff :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  (proposed : L3R37ProposedInput inputs) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  (L3R67ClosingDemand inputs proposed -> L3R68ClosingRawDemand inputs proposed,
   L3R68ClosingRawDemand inputs proposed -> L3R67ClosingDemand inputs proposed)
l3r68ClosingRawIff inputs proposed alignedL alignedR = (toRaw, toHistory)
  where
    0 pointwise : {actorL, actorR : name} -> (births : L3R67SelectedBirths inputs actorL actorR) ->
      ( L3R67AtClosingBirths births -> L3R68AtClosingRaw births
          (\p, q => renameForward (currentNameBijection (endpointRenaming inputs)) p = q),
        L3R67AtClosingBirths births -> L3R68AtClosingRaw births
          (\p, q => renameBackward (currentNameBijection (endpointRenaming inputs)) q = p),
        L3R68AtClosingRaw births (\p, q => renameForward (currentNameBijection (endpointRenaming inputs)) p = q) ->
          L3R67AtClosingBirths births,
        L3R68AtClosingRaw births (\p, q => renameBackward (currentNameBijection (endpointRenaming inputs)) q = p) ->
          L3R67AtClosingBirths births )
    pointwise births =
      (\demand, cutL, cutR => case l3r68SelectedClosingRawIff inputs alignedL alignedR births cutL cutR of
         (toCoordinates, _, _) => fst (toCoordinates (demand cutL cutR)),
       \demand, cutL, cutR => case l3r68SelectedClosingRawIff inputs alignedL alignedR births cutL cutR of
         (toCoordinates, _, _) => snd (toCoordinates (demand cutL cutR)),
       \demand, cutL, cutR => case l3r68SelectedClosingRawIff inputs alignedL alignedR births cutL cutR of
         (_, fromForward, _) => fromForward (demand cutL cutR),
       \demand, cutL, cutR => case l3r68SelectedClosingRawIff inputs alignedL alignedR births cutL cutR of
         (_, _, fromBackward) => fromBackward (demand cutL cutR))

    0 toRaw : L3R67ClosingDemand inputs proposed -> L3R68ClosingRawDemand inputs proposed
    toRaw demand = MkL3R68ClosingRawDemand
      (\actor, stamp, current, cell, found, parent, owned, ordinary =>
        case pointwise (l3r67SelectLeftBirths inputs (exactBirths proposed) actor stamp current cell found parent owned ordinary) of
          (forward, _, _, _) => forward (closingFromLeft demand actor stamp current cell found parent owned ordinary))
      (\actor, stamp, current, cell, found, parent, owned, ordinary =>
        case pointwise (l3r67SelectRightBirths inputs (exactBirths proposed) actor stamp current cell found parent owned ordinary) of
          (_, backward, _, _) => backward (closingFromRight demand actor stamp current cell found parent owned ordinary))

    0 toHistory : L3R68ClosingRawDemand inputs proposed -> L3R67ClosingDemand inputs proposed
    toHistory demand = MkL3R67ClosingDemand
      (\actor, stamp, current, cell, found, parent, owned, ordinary =>
        case pointwise (l3r67SelectLeftBirths inputs (exactBirths proposed) actor stamp current cell found parent owned ordinary) of
          (_, _, forward, _) => forward (rawFromLeft demand actor stamp current cell found parent owned ordinary))
      (\actor, stamp, current, cell, found, parent, owned, ordinary =>
        case pointwise (l3r67SelectRightBirths inputs (exactBirths proposed) actor stamp current cell found parent owned ordinary) of
          (_, _, _, backward) => backward (rawFromRight demand actor stamp current cell found parent owned ordinary))
