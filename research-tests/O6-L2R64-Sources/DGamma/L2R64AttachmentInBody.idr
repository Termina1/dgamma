module DGamma.L2R64AttachmentInBody

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R23ChainWord
import DGamma.L2R63LocatedActionInWord

%default total
%unbound_implicits off

||| The requested root label must occur in the actual body of its
||| containing block. This uses the located bundle member itself.
export
0 attachmentInBody : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, final : SystemState name key value world error} ->
  {tape : Transitions initial final} -> {label : Action name key value world error} -> {at : Nat} ->
  (attachment : AttachedBundleOccurrence name key world error value ne ke tape label at) ->
  Elem label (chainWord (blockBody (containingBlock attachment)))
attachmentInBody {name} {key} {world} {error} {value} {label} attachment =
  replace {p = Elem label}
    (trans (sym (chainWordAppend (memberCore attachment) (memberBundle attachment))) (cong chainWord (memberSplit attachment)))
    (putAfter (chainWord (memberCore attachment)) (chainWord (memberBundle attachment))
      (locatedActionInWord (bundleOccurrence attachment)))
  where
    0 putAfter : (front, remaining : List (Action name key value world error)) -> Elem label remaining -> Elem label (front ++ remaining)
    putAfter [] _ member = member
    putAfter (_ :: rest) remaining member = There (putAfter rest remaining member)
