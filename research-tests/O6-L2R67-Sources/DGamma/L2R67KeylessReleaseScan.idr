module DGamma.L2R67KeylessReleaseScan

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6ForcedScan

%default total
%unbound_implicits off

||| A root declaring no provision has no own release hit on any actual
||| native scanner, even when some earlier removal does release a key.
export
0 keylessReleaseScan : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) ->
  (0 empty : dependencies (componentProvisions comp) = []) -> (offset, bound : Nat) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  scanReleaseOrdinals ne ke comp offset bound trail = []
keylessReleaseScan ne ke comp empty offset bound (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) = Refl
keylessReleaseScan {name} {key} {world} {error} {value} ne ke comp empty offset bound
  (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired sourceNe sourceKe action tag checked) rest tail) =
  rewrite neverHit action in rewrite rejectAnd (offset < bound) in keylessReleaseScan ne ke comp empty (S offset) bound tail
  where
    0 rejectAnd : (seen : Bool) -> seen && False = False
    rejectAnd False = Refl
    rejectAnd True = Refl

    0 noSharedKey : (keys : List key) -> any (\k => elemDec @{ke} k (dependencies (componentProvisions comp))) keys = False
    noSharedKey [] = Refl
    noSharedKey (_ :: later) = rewrite empty in rewritten later
      where
        0 rewritten : (keys : List key) -> any (\k => elemDec @{ke} k (the (List key) [])) keys = False
        rewritten [] = Refl
        rewritten (_ :: rest) = rewritten rest

    0 noParentHit : (parent : Parent name) -> (child : Component key value world error) ->
      childDeclaredOverlap ke comp parent child = False
    noParentHit Root child = Refl
    noParentHit (ChildOf _) child = noSharedKey (dependencies (componentProvisions child))

    0 noLookupHit : (observed : Maybe (Fiber name key value world error)) -> foundChildOverlap ke comp observed = False
    noLookupHit Nothing = Refl
    noLookupHit (Just fiber) = noParentHit (fiberParent fiber) (fiberComponent fiber)

    0 neverHit : (act : Action name key value world error) -> ownChildReleaseStep ne ke comp source act = False
    neverHit (OInsert _ _ _) = Refl
    neverHit (ORetire _) = Refl
    neverHit (ORemove child) = noLookupHit (lookupFiber @{ne} child (registry source))
    neverHit (LBegin _) = Refl
    neverHit (LAdvance _) = Refl
    neverHit (LDivert _) = Refl
    neverHit (LUnload _) = Refl
    neverHit (LLeave _) = Refl
