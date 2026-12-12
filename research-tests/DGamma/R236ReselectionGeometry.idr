module DGamma.R236ReselectionGeometry

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.R232ForcedTailExtension
import DGamma.R233PairSelection
import DGamma.R234OriginalDisposal
import DGamma.R236NativeTape
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The opening-inclusive prefix of a located block followed by its own
||| body and remainder is a double split of the original native run.
export
0 r236LocatedNativeSplit :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {a, z : SystemState name key value world error} -> {run : Transitions a z} ->
  (window : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner run) ->
  appendTransitions (prefixToBlockOpening window) (appendTransitions (blockBody window) (traceAfterBlock window)) = run
r236LocatedNativeSplit window =
  trans (appendTransitionsAssociative (traceBeforeBlock window)
    (MoreTransitions (beginTransition (blockOpening window)) NoTransitions)
    (appendTransitions (blockBody window) (traceAfterBlock window))) (blockDecomposition window)

||| The grown right slice is the old native body followed by the two actual
||| controls. Both decompositions are literal splits of the original run.
||| Width and remainder counts determine only where to read that run.
export
0 r236DisposalRightGeometry :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {left, right : name} ->
  {a, z : SystemState name key value world error} -> {run : Transitions a z} ->
  {old : ActorBlockDecomposition name key world error value nameEq keyEq [left,right] run} ->
  (picked : OriginalPairReselection name key world error value nameEq keyEq left right run old) ->
  (the (start : SystemState name key value world error ** finish : SystemState name key value world error ** Transitions start finish)
     (blockStart (decomposedBlock (reselected picked) right (There Here)) **
      blockEnd (decomposedBlock (reselected picked) right (There Here)) ** blockBody (decomposedBlock (reselected picked) right (There Here))) =
     (blockStart (decomposedBlock old right (There Here)) ** disposalEnd (controls picked) **
      appendTransitions (blockBody (decomposedBlock old right (There Here))) (r234DisposalPrefix (controls picked))),
   the (cut : SystemState name key value world error ** Transitions a cut)
     (blockStart (decomposedBlock (reselected picked) right (There Here)) **
      prefixToBlockOpening (decomposedBlock (reselected picked) right (There Here))) =
     (blockStart (decomposedBlock old right (There Here)) ** prefixToBlockOpening (decomposedBlock old right (There Here))))
r236DisposalRightGeometry {name} {key} {world} {error} {value} {nameEq} {keyEq} {right} {run} {old} picked =
  (r236SameNativeSlice run (prefixToBlockOpening grown) (blockBody grown) (traceAfterBlock grown) (r236LocatedNativeSplit grown)
    (prefixToBlockOpening prior) promoted (disposalRest (controls picked)) promotionSplit sameCut sameWidth,
   r236SameNativePrefix run (prefixToBlockOpening grown) (appendTransitions (blockBody grown) (traceAfterBlock grown))
     (r236LocatedNativeSplit grown) (prefixToBlockOpening prior) (appendTransitions promoted (disposalRest (controls picked)))
     promotionSplit sameCut)
  where
    0 prior : LocatedOpenEpisodeBlock name key world error value nameEq keyEq right run
    prior = decomposedBlock old right (There Here)

    0 grown : LocatedOpenEpisodeBlock name key world error value nameEq keyEq right run
    grown = decomposedBlock (reselected picked) right (There Here)

    0 promoted : Transitions (blockStart prior) (disposalEnd (controls picked))
    promoted = appendTransitions (blockBody prior) (r234DisposalPrefix (controls picked))

    0 promotionSplit : appendTransitions (prefixToBlockOpening prior)
      (appendTransitions promoted (disposalRest (controls picked))) = run
    promotionSplit = trans (cong (appendTransitions (prefixToBlockOpening prior))
      (trans (appendTransitionsAssociative (blockBody prior) (r234DisposalPrefix (controls picked)) (disposalRest (controls picked)))
        (cong (appendTransitions (blockBody prior)) (disposalSplit (controls picked))))) (r236LocatedNativeSplit prior)

    0 sameWidth : transitionCount (blockBody grown) = transitionCount promoted
    sameWidth = trans (successorEqualityInjective (advancedWidth picked))
      (sym (r236NativeAppendCount (blockBody prior) (r234DisposalPrefix (controls picked))))

    0 sameTail : transitionCount (traceAfterBlock grown) = transitionCount (disposalRest (controls picked))
    sameTail = successorEqualityInjective (successorEqualityInjective
      (trans (sym (advancedSuffix picked)) (sym (cong transitionCount (disposalSplit (controls picked))))))

    0 sameCut : transitionCount (prefixToBlockOpening grown) = transitionCount (prefixToBlockOpening prior)
    sameCut = r236FrontCountFromEndAndBody run (prefixToBlockOpening grown) (blockBody grown) (traceAfterBlock grown)
      (r236LocatedNativeSplit grown) (prefixToBlockOpening prior) promoted (disposalRest (controls picked)) promotionSplit sameWidth sameTail
