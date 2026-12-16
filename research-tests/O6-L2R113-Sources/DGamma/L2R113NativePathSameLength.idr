module DGamma.L2R113NativePathSameLength

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R112NativeInput
import DGamma.L2R112LiteralPayloadStep
import DGamma.L2R112LiteralPayloadDeterministic
import DGamma.L2R113NativePayloadPath

%default total
%unbound_implicits off

||| Same fixed input, pair, dictionaries and number of successful requests
||| give the same entire native endpoint, even before either path stops.
export
0 nativePathSameLength : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
  {initial : SystemState name key value world error} ->
  {0 source, leftEnd, rightEnd : NativeInput initialName initialKey initial} -> {0 successes : Nat} ->
  (0 lhs : NativePayloadPath ne ke owner child source leftEnd successes) ->
  (0 rhs : NativePayloadPath ne ke owner child source rightEnd successes) -> leftEnd = rightEnd
nativePathSameLength NativePathDone NativePathDone = Refl
nativePathSameLength {ne} {ke} {owner} {child} {rightEnd}
    (NativePathNext _ left leftRest) (NativePathNext {successes = count} _ right rightRest) =
  nativePathSameLength leftRest
    (replace {p = \same => NativePayloadPath ne ke owner child same rightEnd count}
      (sym (snd (literalPayloadDeterministic left right))) rightRest)
