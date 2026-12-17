module DGamma.CP5L3R68RetainedBirthImage

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R22LocateRetainedCut
import DGamma.CP5L3R22MatchDomains
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5L3R23ClosingCut
import DGamma.CP5L3R23CurrentBirthReadback
import DGamma.CP5L3R23PhysicalClassification
import DGamma.CP5L3R23ScanPhysicalBirth
import DGamma.CP5RawClosingRankSpike
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect the actual generated upstream birth, at its observed stamp. If
||| retained, locate the accepted match on both originals. If discarded,
||| report its own physical closing evidence, with no ancestry recursion.
public export
0 l3r68RetainedBirthImage :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initialL, endL, initialR, endR : SystemState name key value world error} ->
  {tapeL : Transitions initialL endL} -> {tapeR : Transitions initialR endR} ->
  {history : RegistrationGenerationBijection name} ->
  {tree : RegistrationCorrespondenceByGeneration nameEq history tapeL tapeR} ->
  {actor, ancestor : name} -> {stamp : RegistrationGeneration name} ->
  L3R22PairedNativeScan nameEq history Z emptyRegistrationIndex tapeL (leftFinalIndex tree)
    Z emptyRegistrationIndex tapeR (rightFinalIndex tree) [] [] ->
  (observed : CurrentGenerationBirth name key world error value tapeL actor stamp) ->
  currentBirthParent observed = ChildOf ancestor ->
  Either (L3R23ClosingCut nameEq tapeL actor ancestor (currentBirthComponent observed) (generationBirthOrdinal stamp))
    (eventL : RegistrationEvent name key world error value ** eventR : RegistrationEvent name key world error value **
      (L3R22RetainedCut nameEq tapeL eventL, L3R22RetainedCut nameEq tapeR eventR,
       eventChildGeneration eventL = stamp, RegistrationEventMatch history eventL eventR))
l3r68RetainedBirthImage {actor} {ancestor} {stamp} scans observed generated =
  case l3r23ScanPhysicalBirth (nativeLeft scans) actor ancestor (currentBirthComponent observed) (generationBirthOrdinal stamp)
    (trans (l3r23CurrentBirthReadback observed)
      (cong (\owner => Just (OInsert actor owner (currentBirthComponent observed))) generated)) of
    Right closed => Left closed
    Left (eventL ** (memberL, _, _, _, exactL)) => case matchForward (domains scans) eventL (Right memberL) of
      (_ ** (Left empty, _)) => case empty of
        Here impossible
        There _ impossible
      (eventR ** (Right memberR, matched)) => Right (eventL ** eventR **
        (l3r22LocateRetainedCut (nativeLeft scans) eventL memberL, l3r22LocateRetainedCut (nativeRight scans) eventR memberR,
         trans exactL (sym (stampAtOwner (currentBirthStampExact observed))), matched))
  where
    0 stampAtOwner : {n : Nat} -> stamp = MkRegistrationGeneration actor n ->
      stamp = MkRegistrationGeneration actor (generationBirthOrdinal stamp)
    stampAtOwner exact = trans exact (cong (MkRegistrationGeneration actor) (sym (cong generationBirthOrdinal exact)))
