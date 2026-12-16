module DGamma.CP5L3R61ReadStamp

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce the native last-Begin stamp on the original, at the exact
||| physical prefix of a located edge. A physically installed source and
||| actual empty origin suffice; no supplied episode or plan is consumed.
public export
0 l3r61ReadStamp :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {action : Action name key value world error} ->
  (located : LocatedActionOccurrence action whole) ->
  AlignedTransitions name key world error value nameEq keyEq whole ->
  (0 empty : bindings (registry first) = []) ->
  (0 installed : installedAt @{nameEq} actor (actionBeforeState located) = True) ->
  L3R60EpisodeOrigin nameEq keyEq actor whole (beforeActionOccurrence located)
l3r61ReadStamp {name} {key} {world} {error} {value} nameEq keyEq actor {first} located aligned empty installed =
  case alignedAppendSplit (beforeActionOccurrence located) (MoreTransitions (locatedTransition located) (afterActionOccurrence located))
      (replace {p = AlignedTransitions name key world error value nameEq keyEq}
        (sym (actionOccurrenceDecomposition located)) aligned) of
    (prefixAligned, _) => case extractLastOpening nameEq keyEq actor (beforeActionOccurrence located) prefixAligned
        (emptyRegistryUninstalled nameEq actor first empty) installed of
      MkLastOpeningResult pre opened prior opening inside prefixSplit installedInside =>
        MkL3R60EpisodeOrigin
          (MkLocatedActionOccurrence pre opened prior (beginTransition opening)
            (appendTransitions inside (MoreTransitions (locatedTransition located) (afterActionOccurrence located))) Refl
            (trans (sym (appendTransitionsAssociative prior (MoreTransitions (beginTransition opening) inside)
              (MoreTransitions (locatedTransition located) (afterActionOccurrence located))))
              (trans (cong (\leading => appendTransitions leading (MoreTransitions (locatedTransition located) (afterActionOccurrence located))) prefixSplit)
                (actionOccurrenceDecomposition located))))
          opening Refl inside installedInside prefixSplit
