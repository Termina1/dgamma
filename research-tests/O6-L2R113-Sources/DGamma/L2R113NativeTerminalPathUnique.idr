module DGamma.L2R113NativeTerminalPathUnique

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R111DiscoverRequestedPayload
import DGamma.L2R111RequestedPayloadResult
import DGamma.L2R111RequestedPayloadSuccess
import DGamma.L2R112NativeInput
import DGamma.L2R112RequestPayload
import DGamma.L2R112NoFurtherPayload
import DGamma.L2R112LiteralPayloadStep
import DGamma.L2R112LiteralPayloadDeterministic
import DGamma.L2R113NativePayloadPath
import DGamma.L2R113ExcludeLiteralPayloadStep

%default total
%unbound_implicits off

||| Any two complete exact paths from the identical input have the same
||| full native terminal input and successful request count. Not proof
||| object equality and not a comparison of differing selected pairs.
export
0 nativeTerminalPathUnique : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
  {initial : SystemState name key value world error} ->
  {0 source, leftEnd, rightEnd : NativeInput initialName initialKey initial} -> {0 leftCount, rightCount : Nat} ->
  (0 lhs : NativePayloadPath ne ke owner child source leftEnd leftCount) ->
  (0 rhs : NativePayloadPath ne ke owner child source rightEnd rightCount) ->
  (0 leftStop : NoFurtherPayload ne ke owner child leftEnd) ->
  (0 rightStop : NoFurtherPayload ne ke owner child rightEnd) -> (leftEnd = rightEnd, leftCount = rightCount)
nativeTerminalPathUnique NativePathDone NativePathDone _ _ = (Refl, Refl)
nativeTerminalPathUnique {leftEnd} NativePathDone (NativePathNext _ step _) leftStop _ =
  void (excludeLiteralPayloadStep {source = leftEnd} leftStop step)
nativeTerminalPathUnique {rightEnd} (NativePathNext _ step _) NativePathDone _ rightStop =
  void (excludeLiteralPayloadStep {source = rightEnd} rightStop step)
nativeTerminalPathUnique {ne} {ke} {owner} {child} {rightEnd}
    (NativePathNext _ left leftRest) (NativePathNext {successes = count} _ right rightRest) leftStop rightStop =
  case nativeTerminalPathUnique leftRest
    (replace {p = \same => NativePayloadPath ne ke owner child same rightEnd count}
      (sym (snd (literalPayloadDeterministic left right))) rightRest) leftStop rightStop of
    (sameEnd, sameCount) => (sameEnd, cong S sameCount)
