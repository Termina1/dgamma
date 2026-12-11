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

||| Read the actual forward image for either outer interval.
export
0 legacyForwardOutside :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftActor, rightActor : name} ->
  {first, sourceLast, reachedLast : SystemState name key value world error} ->
  {source : Transitions first sourceLast} -> {reached : Transitions first reachedLast} ->
  {abLeft : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftActor source} ->
  {abRight : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightActor source} ->
  {baRight : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightActor reached} ->
  {baLeft : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftActor reached} ->
  {coords : NameBijection Nat} ->
  (layout : MacroAdjacentLayout name key world error value nameEq keyEq abLeft abRight baRight baLeft coords) ->
  (kernel : MacroBoundaryKernel name key world error value nameEq keyEq identityNameBijection coords source reached) ->
  {action : Action name key value world error} -> (hit : LocatedActionOccurrence action source) ->
  Either (LT (locatedActionOrdinal hit) (transitionCount (traceBeforeBlock abLeft)))
    (LTE (transitionCount (traceBeforeBlock abRight) + actorBlockTransitionCount abRight) (locatedActionOrdinal hit)) ->
  (arrivedAction (toMacroRight (macroEdgeOccurrences kernel) hit) = action,
   locatedActionOrdinal (arrivedOccurrence (toMacroRight (macroEdgeOccurrences kernel) hit)) = locatedActionOrdinal hit,
   transitionTag (locatedTransition (arrivedOccurrence (toMacroRight (macroEdgeOccurrences kernel) hit))) = transitionTag (locatedTransition hit))
legacyForwardOutside layout kernel hit side = legacyImageAtFixedOrdinal hit (toMacroRight (macroEdgeOccurrences kernel) hit)
  (case side of
    Left inside => forwardPrefixFixed layout (locatedActionOrdinal hit) inside
    Right outside => forwardSuffixFixed layout (locatedActionOrdinal hit) outside)

||| Read the actual backward image for either outer interval.
export
0 legacyBackwardOutside :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftActor, rightActor : name} ->
  {first, sourceLast, reachedLast : SystemState name key value world error} ->
  {source : Transitions first sourceLast} -> {reached : Transitions first reachedLast} ->
  {abLeft : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftActor source} ->
  {abRight : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightActor source} ->
  {baRight : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightActor reached} ->
  {baLeft : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftActor reached} ->
  {coords : NameBijection Nat} ->
  (layout : MacroAdjacentLayout name key world error value nameEq keyEq abLeft abRight baRight baLeft coords) ->
  (kernel : MacroBoundaryKernel name key world error value nameEq keyEq identityNameBijection coords source reached) ->
  {action : Action name key value world error} -> (hit : LocatedActionOccurrence action reached) ->
  Either (LT (locatedActionOrdinal hit) (transitionCount (traceBeforeBlock baRight)))
    (LTE (transitionCount (traceBeforeBlock baLeft) + actorBlockTransitionCount baLeft) (locatedActionOrdinal hit)) ->
  (arrivedAction (toMacroLeft (macroEdgeOccurrences kernel) hit) = action,
   locatedActionOrdinal (arrivedOccurrence (toMacroLeft (macroEdgeOccurrences kernel) hit)) = locatedActionOrdinal hit,
   transitionTag (locatedTransition (arrivedOccurrence (toMacroLeft (macroEdgeOccurrences kernel) hit))) = transitionTag (locatedTransition hit))
legacyBackwardOutside layout kernel hit side = legacyImageAtFixedOrdinal hit (toMacroLeft (macroEdgeOccurrences kernel) hit)
  (case side of
    Left inside => backwardPrefixFixed layout (locatedActionOrdinal hit) inside
    Right outside => backwardSuffixFixed layout (locatedActionOrdinal hit) outside)
