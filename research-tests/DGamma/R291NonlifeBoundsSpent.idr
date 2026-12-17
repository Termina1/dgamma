module DGamma.R291NonlifeBoundsSpent

import Data.List
import Data.List.Quantifiers
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R288OriginalPaperAt
import DGamma.R291RosterPaperAtHit

%default total
%unbound_implicits off

||| No strictly spent slot can be an original non-lifecycle hit. The
||| supplied offset is measured against the actual opening of this block.
public export
0 r291NonlifeBoundsSpent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  (spent, offset : Nat) ->
  All (R288OriginalPaperAt block) (iterateN spent S (transitionCount (traceBeforeBlock block))) ->
  {request : Action name key value world error} -> (hit : LocatedActionOccurrence request source) ->
  transitionCount (traceBeforeBlock block) + offset = locatedActionOrdinal hit ->
  isLifecycleAction (transitionAction (locatedTransition hit)) = False -> LTE spent offset
r291NonlifeBoundsSpent block spent offset roster hit at nonlife =
  case isLT offset spent of
    No outside => notLTImpliesGTE outside
    Yes inside => void (impossiblePaper (r291RosterPaperAtHit block spent offset inside roster hit at))
  where
    0 impossiblePaper : PaperActivationStep (locatedTransition hit) -> Void
    impossiblePaper (PaperBeginStep request _) = uninhabited (trans (sym nonlife) (cong isLifecycleAction request))
    impossiblePaper (PaperIterStep request _) = uninhabited (trans (sym nonlife) (cong isLifecycleAction request))
    impossiblePaper (PaperFinishStep request _) = uninhabited (trans (sym nonlife) (cong isLifecycleAction request))
