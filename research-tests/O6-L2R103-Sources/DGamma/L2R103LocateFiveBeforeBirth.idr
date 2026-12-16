module DGamma.L2R103LocateFiveBeforeBirth

import Data.DPair
import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R18ReleaseInterval
import DGamma.L2R72LocatePhysicalCut
import DGamma.L2R72PhysicalCut
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R103RootBirthAt
import DGamma.L2R103WidthFiveIndex

%default total
%unbound_implicits off

||| Only the actual pre-birth tape is cut. Geometry determines the
||| ordinal; it does not assert anything about the crossed actions.
export
locateFiveBeforeBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, last : SystemState name key value world error} -> {0 run : Transitions first last} -> {slot : Nat} ->
  (hit : RootBirthAt run slot) ->
  Either (LT (locatedActionOrdinal (rootOccurrence hit)) 5) (FiveBeforeBirth hit)
locateFiveBeforeBirth hit = case widthFiveIndex (locatedActionOrdinal (rootOccurrence hit)) of
  Left short => Left short
  Right (k ** exact) => Right (atOrdinal k exact)
  where
    0 width : (k : Nat) -> (cut : PhysicalCut (beforeActionOccurrence (rootOccurrence hit)) k) ->
      (0 exact : k + 5 = locatedActionOrdinal (rootOccurrence hit)) -> transitionCount (cutSuffix cut) = 5
    width k cut exact = plusLeftCancel k (transitionCount (cutSuffix cut)) 5
      (trans (cong (\n => n + transitionCount (cutSuffix cut)) (sym (cutCount cut)))
        (trans (sym (releaseAppendCount (cutPrefix cut) (cutSuffix cut)))
          (trans (cong transitionCount (cutSplit cut)) (sym exact))))

    atOrdinal : (k : Nat) -> (0 exact : k + 5 = locatedActionOrdinal (rootOccurrence hit)) -> FiveBeforeBirth hit
    atOrdinal k exact =
      case locatePhysicalCut (beforeActionOccurrence (rootOccurrence hit)) (preBirthTrail hit) k of
        Left beyond => void (LTImpliesNotGTE beyond (replace {p = LTE k} exact (lteAddRight {m = 5} k)))
        Right cut => MkFiveBeforeBirth k cut exact (width k cut exact)
          (\other, otherExact => plusRightCancel other k 5 (trans otherExact (sym exact)))
