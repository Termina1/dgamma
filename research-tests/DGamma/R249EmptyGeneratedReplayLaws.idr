module DGamma.R249EmptyGeneratedReplayLaws

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import Data.List.Elem

%default total
%unbound_implicits off

||| Account for the exact deletion/sorting map when no generated birth
||| exists on the original and there are no withdrawals. Any would-be
||| output birth has a genuine origin and is excluded there as well.
public export
0 r249EmptyGeneratedReplayLaws :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final, reached : SystemState name key value world error} ->
  {original : Transitions initial final} -> {canonical : Transitions initial reached} ->
  {origins : ActionRegistrationReplayCorrespondence name key world error value original canonical} ->
  ({child, parent : name} -> {component : Component key value world error} -> LocatedGeneratedRegistration child parent component original -> Void) ->
  CanonicalReplayAccountingLaws name key world error value original canonical [] origins
r249EmptyGeneratedReplayLaws {origins} absent =
  MkCanonicalReplayAccountingLaws (\birth => void (absent birth))
    (\left, right, equal => void (absent (replayGeneratedRegistrationOrigin origins left)))
    (\generation, withdrawn => absurd withdrawn)
