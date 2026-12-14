module DGamma.CP5L3R8CursorTick

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R8AdvanceDepth
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Executable depth counter using only the actual action owner and rule tag.
||| A Begin resets the clock; foreign actions and orchestration do not tick.
public export
l3r8CursorTick :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> name -> Action name key value world error -> RuleTag -> Nat -> Nat
l3r8CursorTick nameEq selected action tag depth =
  case decEq @{nameEq} selected (actionOwner action) of
    No _ => depth
    Yes _ => case action of
      LBegin _ => Z
      LAdvance _ => l3r8AdvanceDepth tag depth
      _ => depth
