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

||| Every located own lifecycle event is physical, not a matching label
||| search. Its dependent native split places it after the common pivot.
export
0 neutralLifeAfterBirthOrdinal : {0 end : SystemState Nat Bool (\key => Unit) Unit String} ->
  (suffix : Transitions (siblingState 10) end) ->
  {0 action : Action Nat Bool (\key => Unit) Unit String} ->
  (life : LocatedActionOccurrence action (appendTransitions siblingPrefix suffix)) ->
  (0 isLife : isLifecycleAction action = True) -> (0 own : actionOwner action = 3) ->
  LT 6 (locatedActionOrdinal life)
neutralLifeAfterBirthOrdinal {action} suffix life isLife own =
  case classifyNativeAppend siblingPrefix suffix life of
    Left inside => void (locatedSatisfiesWord
      (\a => isLifecycleAction a = True -> actionOwner a = the Nat 3 -> Void)
      siblingPrefixNoNeutralLife (prefixLocatedAction life inside) isLife own)
    Right outside => transitive early outside
  where
    0 early : LT 6 (transitionCount siblingPrefix)
    early = LTESucc (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc LTEZero))))))
