module DGamma.R234OriginalDisposalRead

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Section3Example
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionBlocks
import DGamma.R213TwoProvisionSanction
import DGamma.R214bPairClosed
import DGamma.R231Cut16Body
import DGamma.R231Cut16Sanction
import DGamma.R232ForcedTailExtension
import DGamma.R232RepairedCut
import DGamma.R234OriginalDisposal
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The actual clipped nomination has a positive branch on its own
||| globally aligned original trace, with no supplied enlarged grammar.
export
0 r234Cut16RecognizesDisposal : IsJust
  (r234ReselectOriginalPair (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    4 0 (actorDistinct r213PairSwap) (licensedTrace r213PairPlan)
    cut16NominalDecomposition (licensedAlignment r213PairPlan))
r234Cut16RecognizesDisposal = ItIsJust

||| On the original run with the repaired end-18 nomination, the same
||| checker has no next pair to promote. This is not a maximality theorem.
export
0 r234Cut18NoDisposal :
  r234ReselectOriginalPair (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    4 0 (actorDistinct r213PairSwap) (licensedTrace r213PairPlan)
    repairedCutDecomposition (licensedAlignment r213PairPlan) = Nothing
r234Cut18NoDisposal = Refl
