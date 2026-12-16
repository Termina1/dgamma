module DGamma.CP5L3R22QueueMembership

import Data.List.Elem

%default total
%unbound_implicits off

||| Executing a queue edge moves precisely the head occurrence from the
||| future side to the head of the pending side, in either reading direction.
public export
0 l3r22QueueMembership :
  {element : Type} -> {event, newly : element} -> {pending, future : List element} ->
  ( Either (Elem event pending) (Elem event (newly :: future)) ->
      Either (Elem event (newly :: pending)) (Elem event future),
    Either (Elem event (newly :: pending)) (Elem event future) ->
      Either (Elem event pending) (Elem event (newly :: future)) )
l3r22QueueMembership {element} {newly} {pending} {future} = (forward, backward)
  where
    0 forward : {selected : element} -> Either (Elem selected pending) (Elem selected (newly :: future)) ->
      Either (Elem selected (newly :: pending)) (Elem selected future)
    forward (Left old) = Left (There old)
    forward (Right Here) = Left Here
    forward (Right (There later)) = Right later

    0 backward : {selected : element} -> Either (Elem selected (newly :: pending)) (Elem selected future) ->
      Either (Elem selected pending) (Elem selected (newly :: future))
    backward (Left Here) = Right Here
    backward (Left (There old)) = Left old
    backward (Right later) = Right (There later)
