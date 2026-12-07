module DGamma.L2R17ExternalWord

import Builtin
import Prelude.Types
import Prelude.Interfaces
import Prelude.Basics
import Prelude.Num
import Prelude.EqOrd
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import Data.Bool
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Executable ordered root-birth projection of ACTUAL native transitions.
||| It projects births only; production SameExternalOrchestration also
||| retains root controls.
public export
rootBirthWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, finalState : SystemState name key value world error} ->
  Transitions first finalState -> List name
rootBirthWord NoTransitions = []
rootBirthWord (MoreTransitions (Fired ne ke action tag checked) rest) =
  if isExternalRootBirthAction action
    then actionOwner action :: rootBirthWord rest
    else rootBirthWord rest
