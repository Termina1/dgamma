module DGamma.CP5L3R24ResidentPeer

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Positive R23 peer status: the exact event stamp and a real final cell,
||| without any equivalence claim about the two endpoints' cell payloads.
public export
L3R24ResidentPeer :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) ->
  (finalState : SystemState name key value world error) ->
  RegistrationIndexState name -> RegistrationEvent name key world error value -> Type
L3R24ResidentPeer {name} {key} {world} {error} {value} nameEq finalState finalIndex event =
  ( lookupCurrentGeneration @{nameEq} (eventChild event) (indexedLiveGenerations finalIndex) =
      Just (eventChildGeneration event),
    (cell : Fiber name key value world error **
      lookupFiber @{nameEq} (eventChild event) (registry finalState) = Just cell) )
