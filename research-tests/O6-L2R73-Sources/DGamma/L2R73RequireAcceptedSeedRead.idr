module DGamma.L2R73RequireAcceptedSeedRead

import Builtin
import Prelude.Types
import Prelude.Basics
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R72NativeActionRead
import DGamma.L2R3Attached
import DGamma.L2R7CatalogBirth
import DGamma.L2R14PhaseRelease
import DGamma.L2R73ReadAcceptedSeed
import DGamma.L2R73GuardAtSameReleaseSlot
import DGamma.L2R73SeedPhysicalRead
import DGamma.L2R73AcceptedAnchorSeed
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| C11 and the independent source guard do run. Omega acceptance is
||| used only to refute the two possible refusals of that physical read.
||| Its release witness is never returned in place of C11's occurrence.
export
requireAcceptedSeedRead : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  (run : Transitions first last) -> (ne : DecEq name) -> (ke : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (entry : RootCatalogEntry name key world error value) ->
  (pack : AcceptedAnchorSeed ne ke trail entry) -> SeedPhysicalRead pack
requireAcceptedSeedRead run ne ke trail entry pack = case readAcceptedSeed run ne ke trail pack of
  Left beyond => void (impossibleEnd beyond)
  Right (Left (read ** negative)) => void (impossibleGuard read negative)
  Right (Right hit) => hit
  where
    0 orderClash : {n, m : Nat} -> LTE n m -> LT m n -> Void
    orderClash LTEZero tooFar = absurd tooFar
    orderClash (LTESucc earlier) (LTESucc later) = orderClash earlier later

    0 boolClash : False = True -> Void
    boolClash Refl impossible

    0 impossibleEnd : LTE (transitionCount run) (pred (anchorCut pack)) -> Void
    impossibleEnd beyond = case phaseSeedRelease ne ke trail entry (seedEntry pack) (anchorCut pack) (seedCheck pack) of
      ((actor ** release) ** exact) => orderClash beyond
        (replace {p = \slot => LT slot (transitionCount run)} exact (locatedBirthBound (releaseOccurrence release)))

    0 impossibleGuard : (seen : NativeActionRead run (pred (anchorCut pack))) ->
      ownChildReleaseStep ne ke (catalogComponent (seedEntry pack))
        (actionBeforeState (readOccurrence seen)) (readLabel seen) = False -> Void
    impossibleGuard seen negative = case phaseSeedRelease ne ke trail entry (seedEntry pack) (anchorCut pack) (seedCheck pack) of
      ((actor ** release) ** exact) => boolClash (trans (sym negative)
        (guardAtSameReleaseSlot ne ke actor (catalogComponent (seedEntry pack)) release (readLabel seen) (readOccurrence seen)
          (trans (readOrdinal seen) (sym exact))))
