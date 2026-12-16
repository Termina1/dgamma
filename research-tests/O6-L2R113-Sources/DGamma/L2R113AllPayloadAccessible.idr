module DGamma.L2R113AllPayloadAccessible

import Control.WellFounded
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R112NativeInput
import DGamma.L2R112NoFurtherPayload
import DGamma.L2R113NativePayloadPath
import DGamma.L2R113RetainedNativePath
import DGamma.L2R113NormalizeWithNativePath
import DGamma.L2R113PayloadSuccessor
import DGamma.L2R113AccessFromNativeTerminalPath

%default total
%unbound_implicits off

||| Every input of the restricted domain is accessible for this fixed
||| R111 relation; the actual R112 path supplies finite terminal evidence.
export
0 allPayloadAccessible : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, child : name) ->
  {0 initialName : DecEq name} -> {0 initialKey : DecEq key} -> {initial : SystemState name key value world error} ->
  (source : NativeInput initialName initialKey initial) -> Accessible (PayloadSuccessor ne ke owner child) source
allPayloadAccessible ne ke owner child source = retainedAccess (normalizeWithNativePath ne ke owner child source)
  where
    0 retainedAccess : {0 end : NativeInput initialName initialKey initial} -> {0 count : Nat} ->
      (0 actual : RetainedNativePath ne ke owner child source end count) -> Accessible (PayloadSuccessor ne ke owner child) source
    retainedAccess actual = accessFromNativeTerminalPath (successfulPath actual) (terminalExclusion actual)
