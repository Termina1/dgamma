module DGamma.L2R63AttachedWordContainsBundle

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R23ChainWord

%default total
%unbound_implicits off

||| Lift a member of the attached bundle's actual word into the whole
||| trace using both production decompositions. Merely choosing an ordinal
||| or a same-named root in another block would not justify this lift.
export
0 attachedWordContainsBundle : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, final : SystemState name key value world error} ->
  {tape : Transitions initial final} -> {label : Action name key value world error} -> {at : Nat} ->
  (attachment : AttachedBundleOccurrence name key world error value ne ke tape label at) ->
  (wanted : Action name key value world error) -> (0 inBundle : Elem wanted (chainWord (memberBundle attachment))) ->
  Elem wanted (chainWord tape)
attachedWordContainsBundle {name} {key} {world} {error} {value} {ne} {ke} {initial} {final} {tape} attachment wanted inBundle = replace {p = Elem wanted}
  (trans (sym (chainWordAppend opened span)) (cong chainWord wholeExact))
  (afterWords (chainWord opened) (chainWord span) inSpan)
  where
    block : LocatedOpenEpisodeBlock name key world error value ne ke (bundleActor attachment) tape
    block = containingBlock attachment

    0 afterWords : (front, tail : List (Action name key value world error)) -> Elem wanted tail -> Elem wanted (front ++ tail)
    afterWords [] tail member = member
    afterWords (_ :: prior) tail member = There (afterWords prior tail member)

    0 beforeWords : (front, tail : List (Action name key value world error)) -> Elem wanted front -> Elem wanted (front ++ tail)
    beforeWords (_ :: prior) tail Here = Here
    beforeWords (_ :: prior) tail (There later) = There (beforeWords prior tail later)

    0 opened : Transitions initial (blockStart block)
    opened = prefixToBlockOpening block
    0 span : Transitions (blockStart block) final
    span = appendTransitions (blockBody block) (traceAfterBlock block)
    0 wholeExact : appendTransitions opened span = tape
    wholeExact = trans (appendTransitionsAssociative (traceBeforeBlock block)
      (MoreTransitions (beginTransition (blockOpening block)) NoTransitions) span) (blockDecomposition block)

    0 inBody : Elem wanted (chainWord (blockBody block))
    inBody = replace {p = Elem wanted}
      (trans (sym (chainWordAppend (memberCore attachment) (memberBundle attachment))) (cong chainWord (memberSplit attachment)))
      (afterWords (chainWord (memberCore attachment)) (chainWord (memberBundle attachment)) inBundle)

    0 inSpan : Elem wanted (chainWord span)
    inSpan = replace {p = Elem wanted} (sym (chainWordAppend (blockBody block) (traceAfterBlock block)))
      (beforeWords (chainWord (blockBody block)) (chainWord (traceAfterBlock block)) inBody)
