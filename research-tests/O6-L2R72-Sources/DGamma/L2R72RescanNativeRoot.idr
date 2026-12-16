module DGamma.L2R72RescanNativeRoot

import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R7Classifier
import DGamma.L2R72ExactRootCatalogEntry
import DGamma.L2R72NativeActionRead
import DGamma.L2R72ReadNativeAction
import DGamma.L2R72RootScanRead

%default total
%unbound_implicits off

||| A physical query returns no root for a non-Root head or past-end slot.
||| A real Root is rescanned with its own full payload and exact ordinal.
export
rescanNativeRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, last : SystemState name key value world error} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (run : Transitions first last) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (slot : Nat) -> Maybe (RootScanRead ne ke trail slot)
rescanNativeRoot {name} {key} {world} {error} {value} ne ke run trail slot =
  case readNativeAction run trail slot of
    Left beyond => Nothing
    Right (MkNativeActionRead label occurrence ordinal) => atLabel label occurrence ordinal
  where
    atLabel : (label : Action name key value world error) -> (occurrence : LocatedActionOccurrence label run) ->
      (0 exact : locatedActionOrdinal occurrence = slot) -> Maybe (RootScanRead ne ke trail slot)
    atLabel (OInsert root Root comp) occurrence exact = Just (MkRootScanRead root comp occurrence exact
      (keyForcedAt ne ke trail (MkRootCatalogEntry slot root comp) (exactRootCatalogEntry trail root comp slot occurrence exact))
      (observeForcedClassification ne ke trail (MkRootCatalogEntry slot root comp) (exactRootCatalogEntry trail root comp slot occurrence exact))
      (anchorOf ne ke trail slot) Refl)
    atLabel (OInsert child (ChildOf parent) comp) occurrence exact = Nothing
    atLabel (ORetire _) occurrence exact = Nothing
    atLabel (ORemove _) occurrence exact = Nothing
    atLabel (LBegin _) occurrence exact = Nothing
    atLabel (LAdvance _) occurrence exact = Nothing
    atLabel (LDivert _) occurrence exact = Nothing
    atLabel (LLeave _) occurrence exact = Nothing
    atLabel (LUnload _) occurrence exact = Nothing
