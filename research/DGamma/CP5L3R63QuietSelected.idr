module DGamma.CP5L3R63QuietSelected

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.CP5L3R61CapturedBlock
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R62ActorAt
import DGamma.CP5L3R62ProgramAt
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| At a quiet original endpoint a selected native letter has an actual
||| Active owner. Return the owner's completed block at the real stored undo.
public export
0 l3r63QuietSelected :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {selected : List (L3R61Forward whole)} -> {letter : L3R61Forward whole} ->
  (0 settled : quiet @{nameEq} @{keyEq} last = True) -> Elem letter selected ->
  L3R62ActorAt nameEq keyEq actor whole whole selected ->
  (component : Component key value world error ** parent : Parent name ** bit : Bool **
    table : OwnedTable key value (componentProvisions component) **
    view : View name (dependencies (componentDependencies component)) **
    undo : (LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) **
    stamp : L3R60EpisodeOrigin nameEq keyEq actor whole whole **
    (lookupFiber @{nameEq} actor (registry last) = Just (MkFiber component parent bit table (Active undo view)),
     targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq} (MkFiber component parent bit table (Active undo view)) (registry last)) view = True,
     length selected = length (componentProgram component),
     L3R61CapturedBlock nameEq keyEq actor whole (locatedActionOrdinal (episodeBegin stamp)) component last
       (actionAfterState (episodeBegin stamp)) id undo selected))
l3r63QuietSelected _ _ _ _ member (L3R62Off _ _ _ _ _ _) = case member of
  Here impossible
  There _ impossible
l3r63QuietSelected nameEq keyEq actor {last} settled _
    (L3R62On _ _ _ _ _ {component} {parent} {bit} {table} {life = Reloading remaining undo view} found _ _ _) =
  case quietFiberFromState nameEq keyEq last settled actor
      (MkFiber component parent bit table (Reloading remaining undo view)) found of Refl impossible
l3r63QuietSelected nameEq keyEq actor {last} settled _
    (L3R62On _ _ _ _ _ {component} {parent} {bit} {table} {life = Unloading undo view outcome} found _ _ _) =
  case quietFiberFromState nameEq keyEq last settled actor
      (MkFiber component parent bit table (Unloading undo view outcome)) found of Refl impossible
l3r63QuietSelected _ _ _ _ _ (L3R62On _ _ _ _ _ {life = Inactive _} _ _ _ _) impossible
l3r63QuietSelected nameEq keyEq actor {last} settled _
    (L3R62On _ _ _ _ _ {component} {parent} {bit} {table} {life = Active undo view} found program stamp block) =
  case program of
    L3R62Active _ _ count => (component ** parent ** bit ** table ** view ** undo ** stamp **
      (found, quietFiberFromState nameEq keyEq last settled actor (MkFiber component parent bit table (Active undo view)) found, count, block))
