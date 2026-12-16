module DGamma.R290ChooseLastMember

import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R290MemberPosition

%default total
%unbound_implicits off

||| Produce the terminal member by following the physical spine. The
||| endpoint and the member's position are proved by its construction.
public export
0 r290ChooseLastMember :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> (body : Transitions first last) ->
  Either (transitionCount body = Z)
    (before : SystemState name key value world error ** edge : Transition before last **
     member : OccursIn edge body ** S (r290MemberPosition member) = transitionCount body)
r290ChooseLastMember NoTransitions = Left Refl
r290ChooseLastMember (MoreTransitions edge NoTransitions) = Right (_ ** edge ** OccursHere ** Refl)
r290ChooseLastMember (MoreTransitions head rest@(MoreTransitions _ _)) =
  case r290ChooseLastMember rest of
    Left empty => void (uninhabited empty)
    Right (before ** edge ** member ** terminal) => Right (before ** edge ** OccursLater member ** cong S terminal)
