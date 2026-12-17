module DGamma.L2R104RawNameAtWord

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R75NativeRequests
import DGamma.L2R104NativeActionWord
import DGamma.L2R104RawObservedName
import DGamma.L2R104WordAt

%default total
%unbound_implicits off

||| Link the established tape-level raw insertion observation to its
||| action-word observation at the same physical position.
export
0 rawNameAtWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 start, end : SystemState name key value world error} -> (run : Transitions start end) -> (slot : Nat) ->
  rawInsertionNameAt name key world error value slot run = rawObservedName (wordAt slot (nativeActionWord run))
rawNameAtWord NoTransitions slot = Refl
rawNameAtWord (MoreTransitions (Fired ne ke action tag checked) rest) Z =
  case action of
    OInsert n p c => Refl
    ORetire n => Refl
    ORemove n => Refl
    LBegin n => Refl
    LAdvance n => Refl
    LDivert n => Refl
    LUnload n => Refl
    LLeave n => Refl
rawNameAtWord (MoreTransitions (Fired ne ke action tag checked) rest) (S slot) = rawNameAtWord rest slot
