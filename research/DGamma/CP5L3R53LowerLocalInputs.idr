module DGamma.CP5L3R53LowerLocalInputs

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R53OwnTableLocalInputs
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Supply only the local observations for actual installed pairs below the
||| rank bound, in the same original tapes. In particular this need not
||| observe a top-level consumer at the bound.
public export
0 L3R53LowerLocalInputs :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, endL, endR : SystemState name key value world error} -> {tapeL : Transitions first endL} -> {tapeR : Transitions first endR} ->
  SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR -> RegistrationProtocol key value world error -> Nat -> Type
L3R53LowerLocalInputs {name} {key} {world} {error} {value} inputs protocol bound =
  {actor : name} -> {component : Component key value world error} -> {parentL : Parent name} -> {bitL : Bool} ->
  {tableL : OwnedTable key value (componentProvisions component)} ->
  {undoL : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {viewL : View name (dependencies (componentDependencies component))} ->
  {rank : Nat} -> (pair : L3R48OriginalUndoPair inputs actor component parentL bitL tableL undoL viewL) ->
  registrationRank protocol component = Just rank -> LT rank bound -> L3R53OwnTableLocalInputs pair
