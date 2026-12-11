module DGamma.R225LegacyLayoutOccurrence

import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.R222MacroAdjacentLayout
import DGamma.R222MacroOccurrence
import DGamma.R222MacroEndpoint
import DGamma.R224LegacyCoordinates
import DGamma.R224LegacyPhysical
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Preserve the full action and transition tag of the actual image at an
||| outside fixed ordinal; no value-based reselection of an edge.
export
0 legacyImageAtFixedOrdinal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, sourceLast, reachedLast : SystemState name key value world error} ->
  {source : Transitions first sourceLast} -> {reached : Transitions first reachedLast} ->
  {action : Action name key value world error} -> {coord : Nat -> Nat} ->
  (hit : LocatedActionOccurrence action source) ->
  (image : MacroImage name key world error value id coord {source} {target = reached} hit) ->
  coord (locatedActionOrdinal hit) = locatedActionOrdinal hit ->
  (arrivedAction image = action,
   locatedActionOrdinal (arrivedOccurrence image) = locatedActionOrdinal hit,
   transitionTag (locatedTransition (arrivedOccurrence image)) = transitionTag (locatedTransition hit))
legacyImageAtFixedOrdinal {action} hit image fixed =
  (trans (arrivedLabel image) (macroActionIdentity action),
   trans (arrivedOrdinal image) fixed, arrivedTag image)
