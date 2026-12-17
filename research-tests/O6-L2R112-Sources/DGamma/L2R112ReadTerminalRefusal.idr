module DGamma.L2R112ReadTerminalRefusal

import Data.DPair
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R111DiscoverRequestedPayload
import DGamma.L2R111RequestedPayloadResult
import DGamma.L2R112NativeInput
import DGamma.L2R112RequestPayload
import DGamma.L2R112ChildSite
import DGamma.L2R112IsPayloadRefusal
import DGamma.L2R112PayloadRun

%default total
%unbound_implicits off

||| Read back the exact stored refusal and its literal equation and site.
||| This does not evaluate the terminal request again.
export
readTerminalRefusal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
  {0 initial : SystemState name key value world error} -> {0 source, end : NativeInput initialName initialKey initial} ->
  {0 j, endChild, successes : Nat} -> PayloadRun ne ke owner child source j end endChild successes ->
  Subset (RequestedPayloadResult ne ke initialName initialKey owner child (availability end) (endChild + 5))
    (\answer => (ChildSite (tape end) child endChild, IsPayloadRefusal answer,
      requestPayload ne ke owner child end (endChild + 5) = answer))
readTerminalRefusal (PayloadStopped site answer refused literal) = Element answer (site, refused, literal)
readTerminalRefusal (PayloadAdvanced _ _ _ _ _ later) = readTerminalRefusal later
