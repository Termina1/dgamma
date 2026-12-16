module DGamma.L2R103ReadRootBirthAt

import Data.DPair
import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R103NativeEdgeAt
import DGamma.L2R103ReadNativeEdgeAt
import DGamma.L2R103RootBirthAt
import DGamma.L2R103IsRootInsert

%default total
%unbound_implicits off

||| Distinguish an exhausted tape, an actual non-Root, and an actual Root
||| with its whole located occurrence and executable pre-birth witness.
export
readRootBirthAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, last : SystemState name key value world error} ->
  (run : Transitions first last) ->
  DGamma.CP3.AvailabilityTrace name key world error value run -> (slot : Nat) ->
  Either (Either (LTE (transitionCount run) slot)
    (Subset (NativeEdgeAt run slot) (\hit => isRootInsert (edgeLabel hit) = False)))
    (RootBirthAt run slot)
readRootBirthAt {name} {key} {world} {error} {value} run trail slot =
  case readNativeEdgeAt run trail slot of
    Left beyond => Left (Left beyond)
    Right (MkNativeEdgeAt label occurrence preTrail exact) => classify label occurrence preTrail exact
  where
    notRoot : (label : Action name key value world error) ->
      (occurrence : LocatedActionOccurrence label run) ->
      DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence occurrence) ->
      (0 exact : locatedActionOrdinal occurrence = slot) -> (0 negative : isRootInsert label = False) ->
      Either (Either (LTE (transitionCount run) slot)
        (Subset (NativeEdgeAt run slot) (\hit => isRootInsert (edgeLabel hit) = False)))
        (RootBirthAt run slot)
    notRoot label occurrence preTrail exact negative =
      Left (Right (Element (MkNativeEdgeAt label occurrence preTrail exact) negative))

    classify : (label : Action name key value world error) ->
      (occurrence : LocatedActionOccurrence label run) ->
      DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence occurrence) ->
      (0 exact : locatedActionOrdinal occurrence = slot) ->
      Either (Either (LTE (transitionCount run) slot)
        (Subset (NativeEdgeAt run slot) (\hit => isRootInsert (edgeLabel hit) = False)))
        (RootBirthAt run slot)
    classify (OInsert root Root comp) occurrence preTrail exact =
      Right (MkRootBirthAt root comp occurrence preTrail exact)
    classify label@(OInsert _ (ChildOf _) _) hit pre exact = notRoot label hit pre exact Refl
    classify label@(ORetire _) hit pre exact = notRoot label hit pre exact Refl
    classify label@(ORemove _) hit pre exact = notRoot label hit pre exact Refl
    classify label@(LBegin _) hit pre exact = notRoot label hit pre exact Refl
    classify label@(LAdvance _) hit pre exact = notRoot label hit pre exact Refl
    classify label@(LDivert _) hit pre exact = notRoot label hit pre exact Refl
    classify label@(LUnload _) hit pre exact = notRoot label hit pre exact Refl
    classify label@(LLeave _) hit pre exact = notRoot label hit pre exact Refl
