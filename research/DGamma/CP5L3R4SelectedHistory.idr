module DGamma.CP5L3R4SelectedHistory

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Enumerate the actual selected registrations under their original tape,
||| retaining the exact order and the birth/withdrawal witness for every stamp.
export
0 l3r4ClassifySelectedHistory :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  (stamps : List (RegistrationGeneration name)) ->
  ((stamp : RegistrationGeneration name) -> Elem stamp stamps ->
    DeletedGenerationClassification name key world error value nameEq trace stamp) ->
  (entries : List (stamp : RegistrationGeneration name **
    DeletedGenerationClassification name key world error value nameEq trace stamp) **
    map DGamma.CP5ConfluenceDeletionChainSpike.classifiedGeneration entries = stamps)
l3r4ClassifySelectedHistory nameEq trace [] classify = ([] ** Refl)
l3r4ClassifySelectedHistory nameEq trace (stamp :: rest) classify =
  case l3r4ClassifySelectedHistory nameEq trace rest
    (\selected, member => classify selected (There member)) of
    (entries ** exact) =>
      (((stamp ** classify stamp Here) :: entries) ** cong (stamp ::) exact)
