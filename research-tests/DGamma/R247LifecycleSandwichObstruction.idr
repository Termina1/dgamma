module DGamma.R247LifecycleSandwichObstruction

import DGamma.Calculus
import DGamma.CP3
import DGamma.R247LifecycleMark
import DGamma.R247LifecycleWord
import DGamma.R247LifecycleWordAppend
import DGamma.R247AcceptLifecycleRun
import DGamma.R247RejectLifecycleSandwich
import DGamma.R247LocatedLifecycleRun
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Three consecutive native selected/foreign/selected lifecycle cells
||| rule out every full located block of the selected actor on this tape.
||| No endpoint relation or nearby word is used to stand in for the tape.
public export
0 r247LifecycleSandwichObstruction :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {selected : name} ->
  {first, a, b, c, d, end : SystemState name key value world error} ->
  {trace : Transitions first end} ->
  (front : Transitions first a) -> (left : Transition a b) -> (middle : Transition b c) ->
  (right : Transition c d) -> (tail : Transitions d end) ->
  appendTransitions front (MoreTransitions left (MoreTransitions middle (MoreTransitions right tail))) = trace ->
  r247LifecycleMark nameEq selected left = Just True ->
  r247LifecycleMark nameEq selected middle = Just False ->
  r247LifecycleMark nameEq selected right = Just True ->
  Not (LocatedOpenEpisodeBlock name key world error value nameEq keyEq selected trace)
r247LifecycleSandwichObstruction {nameEq} {selected} front left middle right tail same lm mm rm block =
  case trans (sym (r247LocatedLifecycleRun block)) rejects of Refl impossible
  where
    0 rejects : r247AcceptLifecycleRun False False (r247LifecycleWord nameEq selected trace) = False
    rejects = trans (cong (r247AcceptLifecycleRun False False)
      (trans (cong (r247LifecycleWord nameEq selected) (sym same))
        (trans (r247LifecycleWordAppend nameEq selected front (MoreTransitions left (MoreTransitions middle (MoreTransitions right tail))))
          (cong (r247LifecycleWord nameEq selected front ++) (cong2 (::) lm
            (cong2 (::) mm (cong (\mark => mark :: r247LifecycleWord nameEq selected tail) rm)))))))
      (r247RejectLifecycleSandwich False False (r247LifecycleWord nameEq selected front) (r247LifecycleWord nameEq selected tail))
