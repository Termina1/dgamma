module DGamma.R288OriginalPaperAt

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike

%default total
%unbound_implicits off

||| An owned paper activation on the actual original tape, a member of
||| the selected right block at the indicated absolute source ordinal.
public export
0 R288OriginalPaperAt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source -> Nat -> Type
R288OriginalPaperAt {name} {key} {world} {error} {value} {owner} {source} block ordinal =
  (request : Action name key value world error ** hit : LocatedActionOccurrence request source **
    (locatedActionOrdinal hit = ordinal, OccursIn (locatedTransition hit) (actorBlockTrace block),
     PaperActivationStep (locatedTransition hit), transitionActor (locatedTransition hit) = owner))
