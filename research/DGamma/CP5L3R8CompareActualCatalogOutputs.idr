module DGamma.CP5L3R8CompareActualCatalogOutputs

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R6CatalogImagePreservesYieldRank
import DGamma.CP5L3R8CatalogShape
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Shared native tags give an exact match; different native ranks or
||| observable output shapes give an exact exclusion. Equal rank and shape
||| at different tags deliberately leave the full images undecided.
export
0 l3r8CompareActualCatalogOutputs :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) ->
  {parentL, parentR : name} -> {childL, childR : Component key value world error} ->
  {stateL, stateR : SystemState name key value world error} ->
  (yieldL : ParentRegistrationYield protocol nameEq parentL childL stateL) ->
  (yieldR : ParentRegistrationYield protocol nameEq parentR childR stateR) ->
  Either
    (Dec (registrationCatalog protocol (yieldTag yieldL) = registrationCatalog protocol (yieldTag yieldR)))
    (Not (yieldTag yieldL = yieldTag yieldR), childRegistrationRank yieldL = childRegistrationRank yieldR,
      l3r8CatalogShape childL = l3r8CatalogShape childR)
l3r8CompareActualCatalogOutputs {key} {childL} {childR} keyEq protocol nameEq yieldL yieldR =
  case decEq @{the (DecEq Nat) %search} (yieldTag yieldL) (yieldTag yieldR) of
    Yes same => Left (Yes (cong (registrationCatalog protocol) same))
    No different =>
      case decEq @{the (DecEq Nat) %search} (childRegistrationRank yieldL) (childRegistrationRank yieldR) of
        No rankConflict => Left (No (\same => rankConflict (l3r6CatalogImagePreservesYieldRank protocol nameEq yieldL yieldR same)))
        Yes rankAgrees => case compareShape (l3r8CatalogShape childL) (l3r8CatalogShape childR) of
          No shapeConflict => Left (No (\same => shapeConflict (cong l3r8CatalogShape
            (justInjective (trans (sym (catalogYieldsComponent yieldL)) (trans same (catalogYieldsComponent yieldR)))))))
          Yes shapeAgrees => Right (different, rankAgrees, shapeAgrees)
  where
    0 compareList : {item : Type} -> (eq : DecEq item) -> (xs, ys : List item) -> Dec (xs = ys)
    compareList eq [] [] = Yes Refl
    compareList eq [] (_ :: _) = No (\same => case same of Refl impossible)
    compareList eq (_ :: _) [] = No (\same => case same of Refl impossible)
    compareList eq (x :: xs) (y :: ys) = case decEq @{eq} x y of
      No conflict => No (\same => conflict (fst (consInjective same)))
      Yes headExact => case compareList eq xs ys of
        No conflict => No (\same => conflict (snd (consInjective same)))
        Yes tailExact => Yes (cong2 (::) headExact tailExact)

    0 compareShape : (x, y : (List key, List key, List (Maybe Nat))) -> Dec (x = y)
    compareShape (requiresL, providesL, tagsL) (requiresR, providesR, tagsR) =
      case compareList keyEq requiresL requiresR of
        No conflict => No (\same => conflict (cong fst same))
        Yes requiresExact => case compareList keyEq providesL providesR of
          No conflict => No (\same => conflict (cong (fst . snd) same))
          Yes providesExact => case compareList (the (DecEq (Maybe Nat)) %search) tagsL tagsR of
            No conflict => No (\same => conflict (cong (snd . snd) same))
            Yes tagsExact => Yes (cong2 (,) requiresExact (cong2 (,) providesExact tagsExact))
