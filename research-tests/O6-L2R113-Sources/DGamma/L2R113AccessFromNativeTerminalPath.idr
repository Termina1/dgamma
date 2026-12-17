module DGamma.L2R113AccessFromNativeTerminalPath

import Control.WellFounded
import Data.DPair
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
import DGamma.L2R113PayloadSuccessor
import DGamma.L2R113ExcludeLiteralPayloadStep

%default total
%unbound_implicits off

||| Follow any outgoing literal successor. Compare its entire input to
||| the stored next input, then transport accessibility to that successor.
export
0 accessFromNativeTerminalPath : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
  {initial : SystemState name key value world error} -> {0 source, terminal : NativeInput initialName initialKey initial} ->
  {0 successes : Nat} -> (0 path : NativePayloadPath ne ke owner child source terminal successes) ->
  (0 stopped : NoFurtherPayload ne ke owner child terminal) -> Accessible (PayloadSuccessor ne ke owner child) source
accessFromNativeTerminalPath {terminal} NativePathDone stopped =
  Access (\_, (Evidence _ step) => void (excludeLiteralPayloadStep {source = terminal} stopped step))
accessFromNativeTerminalPath {ne} {ke} {owner} {child} (NativePathNext _ first rest) stopped =
  Access (\_, (Evidence _ step) =>
    replace {p = Accessible (PayloadSuccessor ne ke owner child)}
      (snd (literalPayloadDeterministic first step)) (accessFromNativeTerminalPath rest stopped))
