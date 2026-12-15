module DGamma.L2R64ForeignBeginObstructsAttachment

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R23ChainWord
import DGamma.L2R64AttachmentInBody
import DGamma.L2R64BlockWordSplit
import DGamma.L2R64BodyNoForeignBegin
import DGamma.L2R64CannotCrossForeign
import DGamma.L2R64UniqueWordSplit

%default total
%unbound_implicits off

||| A root after a real foreign Begin cannot belong to this actor's
||| contiguous production bundle if the actor's opening is unique and the
||| root label does not already occur between the two openings.
export
0 foreignBeginObstructsAttachment : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, last : SystemState name key value world error} ->
  {tape : Transitions first last} -> {label : Action name key value world error} -> {at : Nat} ->
  (attachment : AttachedBundleOccurrence name key world error value ne ke tape label at) ->
  (foreign : name) -> (0 apart : Not (foreign = bundleActor attachment)) ->
  (beforeOpen, beforeForeign, afterForeign : List (Action name key value world error)) ->
  (0 beforeUnique : Not (Elem (LBegin (bundleActor attachment)) beforeOpen)) ->
  (0 afterUnique : Not (Elem (LBegin (bundleActor attachment)) (beforeForeign ++ LBegin foreign :: afterForeign))) ->
  (0 notYet : Not (Elem label beforeForeign)) ->
  (0 tapeWord : chainWord tape = beforeOpen ++ LBegin (bundleActor attachment) :: (beforeForeign ++ LBegin foreign :: afterForeign)) -> Void
foreignBeginObstructsAttachment {name} {key} {world} {error} {value} {ne} {ke} {tape} attachment foreign apart beforeOpen beforeForeign afterForeign
  beforeUnique afterUnique notYet tapeWord = cannotCrossForeign beforeForeign afterForeign
    (chainWord (blockBody block)) (chainWord (traceAfterBlock block)) notYet
    (bodyNoForeignBegin apart (blockActorOnly block)) split (attachmentInBody attachment)
  where
    block : LocatedOpenEpisodeBlock name key world error value ne ke (bundleActor attachment) tape
    block = containingBlock attachment

    0 split : chainWord (blockBody block) ++ chainWord (traceAfterBlock block) =
      beforeForeign ++ LBegin foreign :: afterForeign
    split = uniqueWordSplit (chainWord (traceBeforeBlock block))
      (chainWord (blockBody block) ++ chainWord (traceAfterBlock block)) beforeOpen
      (beforeForeign ++ LBegin foreign :: afterForeign) beforeUnique afterUnique
      (trans (blockWordSplit block) tapeWord)
