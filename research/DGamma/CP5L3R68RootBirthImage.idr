module DGamma.CP5L3R68RootBirthImage

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R23CurrentBirthReadback
import DGamma.CP5L3R7ExternalRootBirthImage
import DGamma.CP5L3R7LocateObservedAction
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Follow the observed physical root insertion through CP3's original
||| root-birth correspondence. Its paired site may differ physically and
||| must not be identified with the other observed parent just by its tag.
public export
0 l3r68RootBirthImage :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initialL, endL, initialR, endR : SystemState name key value world error} ->
  {tapeL : Transitions initialL endL} -> {tapeR : Transitions initialR endR} ->
  {history : RegistrationGenerationBijection name} ->
  {root : name} -> {stamp : RegistrationGeneration name} ->
  ExternalRootBirthCorrespondence history Z tapeL Z tapeR ->
  (observed : CurrentGenerationBirth name key world error value tapeL root stamp) ->
  currentBirthParent observed = Root ->
  (peer : LocatedActionOccurrence (OInsert root Root (currentBirthComponent observed)) tapeR **
    generationForward history stamp = locatedRegistrationGeneration peer)
l3r68RootBirthImage {name} {key} {world} {error} {value} {tapeL} {tapeR} {history} {root} {stamp}
    roots observed rooted =
  case l3r7ExternalRootBirthImage roots root (currentBirthComponent observed) (generationBirthOrdinal stamp)
    (trans (l3r23CurrentBirthReadback observed)
      (cong (\owner => Just (OInsert root owner (currentBirthComponent observed))) rooted)) of
    (site ** (exact, mapped)) => case l3r7LocateObservedAction tapeR site
      (OInsert root Root (currentBirthComponent observed)) exact of
      (peer ** peerSite) => (peer ** trans (cong (generationForward history) (stampAtOwner (currentBirthStampExact observed)))
        (trans mapped (cong (MkRegistrationGeneration root) (sym peerSite))))
  where
    0 stampAtOwner : {n : Nat} -> stamp = MkRegistrationGeneration root n ->
      stamp = MkRegistrationGeneration root (generationBirthOrdinal stamp)
    stampAtOwner exact = trans exact (cong (MkRegistrationGeneration root) (sym (cong generationBirthOrdinal exact)))
