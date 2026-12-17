module DGamma.CP5L3R11InertFiberReadback

import DGamma.Calculus
import DGamma.Coeffects

%default total
%unbound_implicits off

||| Inspect a lookup result only. This does not read a scanner, choose a
||| generation, check support, or classify childlessness.
public export
l3r11InertFiberReadback :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (row : Maybe (Fiber name key value world error)) ->
  Maybe (fiber : Fiber name key value world error **
    (row = Just fiber, retired fiber = True, fiberLifecycle fiber = Inactive Nothing,
     bindings (ownedValues (fiberTable fiber)) = []))
l3r11InertFiberReadback
  (Just fiber@(MkFiber _ _ True (MkOwnedTable (MkCoeffectContext [] _) _) (Inactive Nothing))) =
    Just (fiber ** (Refl, Refl, Refl, Refl))
l3r11InertFiberReadback _ = Nothing
