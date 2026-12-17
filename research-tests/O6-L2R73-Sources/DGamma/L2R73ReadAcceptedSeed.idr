module DGamma.L2R73ReadAcceptedSeed

import Builtin
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R72NativeActionRead
import DGamma.L2R72ReadNativeAction
import DGamma.L2R73SeedPhysicalRead
import DGamma.L2R73AcceptedAnchorSeed
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| C11 reads pred of the selected maximum on the same tape. Test the
||| real seed payload at that source; keep any negative guard at its actual
||| occurrence. No conversion to scanReleaseOrdinals or search for a new hit.
export
readAcceptedSeed : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  (run : Transitions first last) -> (ne : DecEq name) -> (ke : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  {entry : RootCatalogEntry name key world error value} ->
  (pack : AcceptedAnchorSeed ne ke trail entry) ->
  Either (LTE (transitionCount run) (pred (anchorCut pack)))
    (Either (seen : NativeActionRead run (pred (anchorCut pack)) **
       ownChildReleaseStep ne ke (catalogComponent (seedEntry pack))
         (actionBeforeState (readOccurrence seen)) (readLabel seen) = False)
      (SeedPhysicalRead pack))
readAcceptedSeed run ne ke trail pack = case readNativeAction run trail (pred (anchorCut pack)) of
  Left beyond => Left beyond
  Right occurrence => Right (test occurrence
    (ownChildReleaseStep ne ke (catalogComponent (seedEntry pack))
      (actionBeforeState (readOccurrence occurrence)) (readLabel occurrence)) Refl)
  where
    test : (seen : NativeActionRead run (pred (anchorCut pack))) -> (flag : Bool) ->
      (read : ownChildReleaseStep ne ke (catalogComponent (seedEntry pack))
        (actionBeforeState (readOccurrence seen)) (readLabel seen) = flag) ->
      Either (off : NativeActionRead run (pred (anchorCut pack)) **
        ownChildReleaseStep ne ke (catalogComponent (seedEntry pack))
          (actionBeforeState (readOccurrence off)) (readLabel off) = False) (SeedPhysicalRead pack)
    test seen False read = Left (seen ** read)
    test seen True read = Right (MkSeedPhysicalRead seen read)
