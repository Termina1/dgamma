module DGamma.CP5L3R21DemandComplete

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R21DemandStamps
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Every row of the supplied environment whose actual registry cell is
||| generated is covered by the demand scan. This does not claim that an
||| arbitrary input environment contains precisely the current generations.
public export
0 l3r21DemandComplete :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (fibers : Registry name key value world error) ->
  {live : GenerationEnvironment name} -> {actor, parent : name} -> {stamp : RegistrationGeneration name} ->
  Elem (actor, stamp) live -> (cell : Fiber name key value world error) ->
  (0 found : lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor fibers = Just cell) ->
  (0 generated : fiberParent cell = ChildOf parent) ->
  Elem stamp (l3r21DemandStamps {name} {key} {value} {world} {error} nameEq live fibers)
l3r21DemandComplete {name} {key} {value} {world} {error} nameEq fibers Here cell found generated =
  rewrite found in rewrite generated in Here
l3r21DemandComplete {name} {key} {value} {world} {error} nameEq fibers
  {live = (headName, headStamp) :: rest} (There later) cell found generated =
    include (lookupFiber {name} {key} {value} {world} {error} @{nameEq} headName fibers) Refl
      (l3r21DemandComplete {name} {key} {value} {world} {error} nameEq fibers later cell found generated)
  where
    0 include : (observed : Maybe (Fiber name key value world error)) ->
      (0 exact : lookupFiber {name} {key} {value} {world} {error} @{nameEq} headName fibers = observed) ->
      Elem stamp (l3r21DemandStamps {name} {key} {value} {world} {error} nameEq rest fibers) ->
      Elem stamp (l3r21DemandStamps {name} {key} {value} {world} {error} nameEq ((headName, headStamp) :: rest) fibers)
    include Nothing exact inTail = rewrite exact in inTail
    include (Just headCell) exact inTail = guardParent (fiberParent headCell) Refl
      where
        0 guardParent : (role : Parent name) -> (0 readback : fiberParent headCell = role) ->
          Elem stamp (l3r21DemandStamps {name} {key} {value} {world} {error} nameEq ((headName, headStamp) :: rest) fibers)
        guardParent Root readback = rewrite exact in rewrite readback in inTail
        guardParent (ChildOf _) readback = rewrite exact in rewrite readback in There inTail
