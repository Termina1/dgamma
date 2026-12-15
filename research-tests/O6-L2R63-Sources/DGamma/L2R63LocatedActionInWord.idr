module DGamma.L2R63LocatedActionInWord

import Data.List
import Data.List.Elem
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R23ChainWord

%default total
%unbound_implicits off

||| A physical occurrence contributes its label to the actual tape word.
||| No equality of proof-bearing prefixes or of complete states is needed.
export
0 locatedActionInWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {label : Action name key value world error} -> (loc : LocatedActionOccurrence label tape) ->
  Elem label (chainWord tape)
locatedActionInWord {tape} {label} (MkLocatedActionOccurrence before after site (Fired ne ke action tag checked) tail same split) =
  replace {p = Elem label}
    (trans (sym (chainWordAppend site (MoreTransitions (Fired ne ke action tag checked) tail))) (cong chainWord split))
    (atPrefix (chainWord site) (chainWord tail) (replace {p = \v => Elem v (action :: chainWord tail)} same Here))
  where
    0 atPrefix : {head : Action name key value world error} ->
      (front, remaining : List (Action name key value world error)) -> Elem label (head :: remaining) -> Elem label (front ++ (head :: remaining))
    atPrefix [] remaining member = member
    atPrefix (_ :: prior) remaining member = There (atPrefix prior remaining member)
