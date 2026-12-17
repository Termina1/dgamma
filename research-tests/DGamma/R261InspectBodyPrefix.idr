module DGamma.R261InspectBodyPrefix

import DGamma.Calculus
import DGamma.R261AdvanceHead
import DGamma.R261AdvancePrefix
import DGamma.R261AdvanceStop
import DGamma.R261ObserveAdvanceHead
import Decidable.Equality

%default total
%unbound_implicits off

||| Erased inspection of the literal body. Recurse only after the actual
||| head is certified Iter. A Finish neither requires nor inspects a pure
||| tail; any other label retains the first exact interruption instead.
public export
0 r261InspectBodyPrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (owner : name) ->
  {first, final : SystemState name key value world error} -> (body : Transitions first final) ->
  Either (R261AdvanceStop owner body)
    (word : List (Action name key value world error, RuleTag) ** R261AdvancePrefix owner body word)
r261InspectBodyPrefix nameEq owner NoTransitions = Left R261StoppedAtEnd
r261InspectBodyPrefix nameEq owner (MoreTransitions edge rest) =
  case r261ObserveAdvanceHead nameEq owner edge of
    R261HeadStop refused => Left (R261StoppedAtHead edge rest refused)
    R261HeadFinish request rule => Right ([(LAdvance owner, LFinishTag)] ** R261PrefixFinish edge rest request rule)
    R261HeadIter request rule => case r261InspectBodyPrefix nameEq owner rest of
      Left stopped => Left (R261StoppedAfterIter edge rest request rule stopped)
      Right (word ** leading) => Right (((LAdvance owner, LIterTag) :: word) **
        R261PrefixIter edge rest request rule leading)
