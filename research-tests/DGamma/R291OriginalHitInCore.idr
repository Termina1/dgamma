module DGamma.R291OriginalHitInCore

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R236ReselectionGeometry
import DGamma.R264EqualWidthSuffix

%default total
%unbound_implicits off

||| Given the measured strict core slot of an actual original hit, read
||| that native position and compare suffix heads on the same source.
||| The membership returned is for the input hit's transition itself.
public export
0 r291OriginalHitInCore :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, final : SystemState name key value world error} -> {source : Transitions first final} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  {cut : SystemState name key value world error} ->
  (core : Transitions (blockStart block) cut) -> (bundle : Transitions cut (blockEnd block)) ->
  appendTransitions core bundle = blockBody block ->
  {action : Action name key value world error} -> (hit : LocatedActionOccurrence action source) ->
  (slot : Nat) -> LT slot (transitionCount core) ->
  transitionCount (traceBeforeBlock block) + S slot = locatedActionOrdinal hit ->
  OccursIn (locatedTransition hit) core
r291OriginalHitInCore {name} {key} {world} {error} {value} {final} {source} block core bundle exact hit slot bounded at =
  select (o19SelectOrdinal core slot bounded)
  where
    0 split : appendTransitions (prefixToBlockOpening block)
      (appendTransitions core (appendTransitions bundle (traceAfterBlock block))) = source
    split = trans (cong (appendTransitions (prefixToBlockOpening block))
      (trans (sym (appendTransitionsAssociative core bundle (traceAfterBlock block)))
        (cong (\segment => appendTransitions segment (traceAfterBlock block)) exact))) (r236LocatedNativeSplit block)

    0 measured : transitionCount (prefixToBlockOpening block) + slot = locatedActionOrdinal hit
    measured = trans (cong (+ slot) (transitionPrefixLength (traceBeforeBlock block) (beginTransition (blockOpening block))))
      (trans (plusSuccRightSucc (transitionCount (traceBeforeBlock block)) slot) at)

    0 sameHead : {a, b : SystemState name key value world error} ->
      (edge : Transition a b) -> (tail : Transitions b final) -> OccursIn edge core ->
      the (state : SystemState name key value world error ** Transitions state final) (a ** MoreTransitions edge tail) =
        (actionBeforeState hit ** MoreTransitions (locatedTransition hit) (afterActionOccurrence hit)) ->
      OccursIn (locatedTransition hit) core
    sameHead _ _ member Refl = member

    0 select : O19OccurrenceAt name key world error value core slot -> OccursIn (locatedTransition hit) core
    select local = compare
      (o19EmbedLocalOrdinal source (prefixToBlockOpening block) core (appendTransitions bundle (traceAfterBlock block)) split slot local)
      (o19EmbeddedLocalMember source (prefixToBlockOpening block) core (appendTransitions bundle (traceAfterBlock block)) split slot local)
      where
        0 compare : (chosen : O19OccurrenceAt name key world error value source (transitionCount (prefixToBlockOpening block) + slot)) ->
          OccursIn (locatedTransition (atLocation chosen)) core -> OccursIn (locatedTransition hit) core
        compare (MkO19OccurrenceAt _ chosen position) member =
          sameHead (locatedTransition chosen) (afterActionOccurrence chosen) member
            (r264EqualWidthSuffix (beforeActionOccurrence chosen)
              (MoreTransitions (locatedTransition chosen) (afterActionOccurrence chosen))
              (beforeActionOccurrence hit) (MoreTransitions (locatedTransition hit) (afterActionOccurrence hit))
              (trans (actionOccurrenceDecomposition chosen) (sym (actionOccurrenceDecomposition hit)))
              (trans position measured))
