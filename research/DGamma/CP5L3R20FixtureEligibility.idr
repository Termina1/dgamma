module DGamma.CP5L3R20FixtureEligibility

import DGamma.CP3
import DGamma.CP5L3R12FixtureActivations
import DGamma.CP5L3R12RawDiscardIndex
import DGamma.CP5L3R14CrossedCatalog
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R14CrossedRankGraph
import DGamma.CP5L3R14CrossedRankRows
import DGamma.CP5L3R14SignatureRank
import DGamma.CP5L3R14TagSignature
import DGamma.CP5L3R14VoidKeyProtocol
import DGamma.CP5L3R14YieldEvidence
import DGamma.CP5L3R14YieldFromObserved
import DGamma.CP5L3R15ChildOneCursor
import DGamma.CP5L3R15ChildOneSource
import DGamma.CP5L3R15ChildOneYield
import DGamma.CP5L3R15ChildThreeCursor
import DGamma.CP5L3R15ChildThreeSource
import DGamma.CP5L3R15ChildThreeYield
import DGamma.CP5L3R15ChildTwoCursor
import DGamma.CP5L3R15ChildTwoSource
import DGamma.CP5L3R15ChildTwoYield
import DGamma.CP5L3R15CrossedTail
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15FixtureCursor
import DGamma.CP5L3R17AlignedBirth
import DGamma.CP5L3R17Birth
import DGamma.CP5L3R17ChildOneBirth
import DGamma.CP5L3R17ChildOnePrefix
import DGamma.CP5L3R17ChildThreeBirth
import DGamma.CP5L3R17ChildThreePrefix
import DGamma.CP5L3R17ChildTwoBirth
import DGamma.CP5L3R17ChildTwoPrefix
import DGamma.CP5L3R17CrossedChildOneAligned
import DGamma.CP5L3R17CrossedChildThreeAligned
import DGamma.CP5L3R17CrossedExternalRoot
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R17ExternalBirth
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R17PendingSlot
import DGamma.CP5L3R18AnchorFailure
import DGamma.CP5L3R18BirthCandidate
import DGamma.CP5L3R18CrossedBirthCandidates
import DGamma.CP5L3R18NativeBirthPath
import DGamma.CP5L3R18PoolMatch
import DGamma.CP5L3R18ResolveAncestry
import DGamma.CP5L3R18SelectBirthInPool
import DGamma.CP5L3R20ActivationLedgers
import DGamma.CP5L3R20ActivationPair
import DGamma.CP5L3R20AlignedActivationPath
import DGamma.CP5L3R20BirthEligibility
import DGamma.CP5L3R20FixtureActivationPairs
import DGamma.CP5L3R20FixtureCandidate
import DGamma.CP5L3R20FixtureNativeOpenings
import DGamma.CP5L3R20FixturePool
import DGamma.CP5L3R20FixtureSelect
import DGamma.CP5L3R20SelectFromPairs
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.Calculus
import DGamma.Coeffects
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Independently of selection, the three diagonal birth matches use the
||| actual paired activations: sibling paths have the root class, while
||| the grandchild path first descends through the Child1 class.
public export
0 l3r20FixtureEligibility : (sideL, sideR : Bool) -> (role : Fin 3) ->
  L3R20BirthEligibility (l3r20FixtureActivationPairs sideL sideR)
    (l3r20FixtureCandidate sideL role) (l3r20FixtureCandidate sideR role)
l3r20FixtureEligibility sideL sideR FZ = MkL3R20BirthEligibility Refl Refl
  (L3R20AtActivation 0 0 _ Here L3R20AtRoots)
  (l3r17CrossedChildOneAligned sideL sideR)
l3r20FixtureEligibility sideL sideR (FS FZ) = MkL3R20BirthEligibility Refl Refl
  (L3R20AtActivation 1 1 _ Here L3R20AtRoots)
  (L3R17AlignGenerated (l3r17ChildTwoBirth sideL) (l3r17ChildTwoBirth sideR) Refl Refl
    (L3R17AlignExternal (l3r17CrossedExternalRoot sideL) (l3r17CrossedExternalRoot sideR)))
l3r20FixtureEligibility sideL sideR (FS (FS FZ)) = MkL3R20BirthEligibility Refl Refl
  (L3R20AtActivation 0 2 _ (There Here) (L3R20AtActivation 0 0 _ Here L3R20AtRoots))
  (l3r17CrossedChildThreeAligned sideL sideR)
