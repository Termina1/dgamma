module DGamma.L2R35NeutralOrdinals

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R23ChainWord
import DGamma.L2R33AppendedLocations
import DGamma.L2R33LocatedPrefix
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Classification at all ten physical slots of the actual shared prefix.
||| The Child3 insert is present, but none of these are Child3 life actions.
export
0 siblingPrefixNoNeutralLife : All
  (\a => isLifecycleAction a = True -> actionOwner a = the Nat 3 -> Void)
  (chainWord siblingPrefix)
siblingPrefixNoNeutralLife =
  notLife :: otherOwner :: notLife :: otherOwner :: notLife :: otherOwner ::
  notLife :: otherOwner :: notLife :: notLife :: []
  where
    notLife : {0 x : Type} -> False = True -> x -> Void
    notLife Refl impossible
    otherOwner : True = True -> the Nat 0 = 3 -> Void
    otherOwner flag Refl impossible
