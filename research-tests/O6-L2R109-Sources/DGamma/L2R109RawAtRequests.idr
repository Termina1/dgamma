module DGamma.L2R109RawAtRequests

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R75NativeRequests
import DGamma.L2R104WordAt
import DGamma.L2R109RawRequestName

%default total
%unbound_implicits off

||| Interpret the actual word at any physical ordinal, including outside.
export
0 rawAtRequests : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} -> (run : Transitions a z) -> (slot : Nat) ->
  rawInsertionNameAt name key world error value slot run = fromMaybe Nothing (wordAt slot (map rawRequestName (nativeRequests run)))
rawAtRequests NoTransitions slot = Refl
rawAtRequests (MoreTransitions (Fired ne ke action tag checked) tail) Z =
  case action of
    OInsert n p c => Refl
    ORetire n => Refl
    ORemove n => Refl
    LBegin n => Refl
    LAdvance n => Refl
    LDivert n => Refl
    LLeave n => Refl
    LUnload n => Refl
rawAtRequests (MoreTransitions (Fired ne ke action tag checked) tail) (S slot) = rawAtRequests tail slot
