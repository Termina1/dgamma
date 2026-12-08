module DGamma.L2R29Occupancy

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorOpen
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R24Lifetime
import DGamma.L2R28BlockedInsert
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Interpret a registry lookup as membership in its real entry list.
export
0 lookupFiberInRegistryEntries : {name, key, world, error : Type} -> {value : key -> Type} ->
  (reader : DecEq name) -> (source : Registry name key value world error) ->
  (child : name) -> (fiber : Fiber name key value world error) ->
  (0 found : lookupFiber @{reader} child source = Just fiber) ->
  Elem (Bind child fiber) (registryFibers source)
lookupFiberInRegistryEntries reader (MkCoeffectContext entries _) child fiber found =
  lookupEntryElemOpenAnchor reader child entries fiber found
