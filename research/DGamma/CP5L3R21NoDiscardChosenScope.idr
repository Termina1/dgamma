module DGamma.CP5L3R21NoDiscardChosenScope

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R18ChosenEndpoint
import DGamma.CP5L3R18ClosingRow
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| If a chosen-endpoint result exists at a tree with no discarded
||| generations, its scopes force pointwise agreement with the input map.
||| This is a consumer law, not a producer of endpoint equivalence.
public export
0 l3r21NoDiscardChosenScope :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  (0 noLeft : leftDeletedGenerations (generatedRegistrationTree inputs) = []) ->
  (0 noRight : rightDeletedGenerations (generatedRegistrationTree inputs) = []) ->
  (result : L3R18ChosenEndpoint nameEq keyEq inputs) ->
  (actor : name) ->
  ( renameForward (chosen result) actor = renameForward (currentNameBijection (endpointRenaming inputs)) actor,
    renameBackward (chosen result) actor = renameBackward (currentNameBijection (endpointRenaming inputs)) actor )
l3r21NoDiscardChosenScope noLeft noRight result actor =
  ( case forwardScope result actor of
      Left same => same
      Right (row, _) => void (uninhabited (replace {p = Elem (MkRegistrationGeneration actor (ordinal row))}
        noLeft (discardedStamp row))),
    case backwardScope result actor of
      Left same => same
      Right (row, _) => void (uninhabited (replace {p = Elem (MkRegistrationGeneration actor (ordinal row))}
        noRight (discardedStamp row))) )
