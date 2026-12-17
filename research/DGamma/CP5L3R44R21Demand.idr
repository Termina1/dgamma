module DGamma.CP5L3R44R21Demand

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7CheckedWordCapital
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R11WordLiveEnvironment
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R18FixedBirthEvidence
import DGamma.CP5L3R21FixedMaps
import DGamma.CP5L3R21InputTreeReadback
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R21SameInputs
import DGamma.CP5L3R31FixedBirthAtR21
import DGamma.CP5L3R37BilateralBirths
import DGamma.CP5L3R37BirthsFromR18
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R44AtExactBirths
import DGamma.CP5L3R44AtRetainedNoRetire
import DGamma.CP5L3R44NoCheckedRetire
import DGamma.CP5L3R44R21WordNoRetire
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Genuine portable admission on the existing moved R21 registration.
||| Use the R18 aligned packets at the supplied maps, the exact R21 tree,
||| and raw word absence. No A9, endpoint, retirement bit or schedule input.
public export
0 l3r44R21Demand : L3R43PortableStaticDemand (DPair.fst l3r21SameInputs)
l3r44R21Demand = l3r44AtExactBirths (DPair.fst l3r21SameInputs) (l3r37BirthsFromR18 l3r31FixedBirthAtR21)
  (\bornL, bornR, liveL, liveR, image, _ => l3r44AtRetainedNoRetire (DPair.fst l3r21SameInputs)
    (fst (l3r7CheckedWordCapital (DPair.snd (DPair.snd (l3r21RetainedReach False)))))
    (fst (l3r7CheckedWordCapital (DPair.snd (DPair.snd (l3r21RetainedReach True)))))
    (fst (snd (snd l3r21InputTreeReadback)))
    (\_, packet => l3r44NoCheckedRetire (DPair.snd (DPair.snd (l3r21RetainedReach False))) (l3r44R21WordNoRetire False) packet)
    (\_, packet => l3r44NoCheckedRetire (DPair.snd (DPair.snd (l3r21RetainedReach True))) (l3r44R21WordNoRetire True) packet)
    bornL bornR liveL liveR image)
