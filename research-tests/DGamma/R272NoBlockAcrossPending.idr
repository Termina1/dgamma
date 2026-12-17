module DGamma.R272NoBlockAcrossPending

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.R269LocateSegment
import DGamma.R272BlockBodySplit
import DGamma.R272OwnerLifeBlockBounds
import DGamma.R272RootBeforeLifeInBody

%default total
%unbound_implicits off

||| Owner Begin < pending Root < owner Finish on the same tape rules
||| out every complete located block for that owner. No assumption that
||| the two lifecycle occurrences belong to one activation is needed.
public export
0 r272NoBlockAcrossPending : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, root : name} -> {component : Component key value world error} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (opening : LocatedActionOccurrence (LBegin owner) tape) ->
  (input : LocatedActionOccurrence (OInsert root Root component) tape) ->
  (later : LocatedActionOccurrence (LAdvance owner) tape) ->
  LT (locatedActionOrdinal opening) (locatedActionOrdinal input) ->
  LT (locatedActionOrdinal input) (locatedActionOrdinal later) ->
  Not (LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape)
r272NoBlockAcrossPending opening input later before after block =
  case r269LocateSegment (prefixToBlockOpening block) (blockBody block) (traceAfterBlock block)
      (r272BlockBodySplit block) input rootLower (transitive after (lteSuccLeft finishUpper)) of
    (localInput ** inputAt) => case r269LocateSegment (prefixToBlockOpening block) (blockBody block) (traceAfterBlock block)
        (r272BlockBodySplit block) later (transitive rootLower (lteSuccLeft after)) finishUpper of
      (localFinish ** finishAt) =>
        r272RootBeforeLifeInBody localInput localFinish
          (cancel (transitionCount (prefixToBlockOpening block))
            (replace {p = \index => LT index (transitionCount (prefixToBlockOpening block) + locatedActionOrdinal localFinish)} inputAt
              (replace {p = LT (locatedActionOrdinal input)} finishAt after))) Refl (blockActorOnly block)
  where
    0 rootLower : LTE (transitionCount (prefixToBlockOpening block)) (locatedActionOrdinal input)
    rootLower = replace {p = \index => LTE index (locatedActionOrdinal input)}
      (sym (transitionPrefixLength (traceBeforeBlock block) (beginTransition (blockOpening block))))
      (transitive (LTESucc (fst (r272OwnerLifeBlockBounds block opening Refl Refl))) before)

    0 finishUpper : LT (locatedActionOrdinal later) (transitionCount (prefixToBlockOpening block) + transitionCount (blockBody block))
    finishUpper = snd (r272OwnerLifeBlockBounds block later Refl Refl)

    0 cancel : (added : Nat) -> {a, b : Nat} -> LT (added + a) (added + b) -> LT a b
    cancel Z smaller = smaller
    cancel (S k) (LTESucc smaller) = cancel k smaller
