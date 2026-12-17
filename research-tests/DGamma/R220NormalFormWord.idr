module DGamma.R220NormalFormWord

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalGuardLinearization
import DGamma.Metatheory
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalRootProjection
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R174O17ProvisionProtocol
import DGamma.R213ProvisionSource
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import public DGamma.R220NormalFormAlphabet
import DGamma.R220NormalFormTape
import DGamma.R220OrderFreeInputs
import DGamma.Section3Example
import Data.List
import Data.List.Elem
import Data.Nat
import Data.Nat.Order.Properties
import Decidable.Equality

%default total
%unbound_implicits off

||| Number the actual reached native edges, not merely a parallel candidate
||| list. In particular 10 and 11 now precede the lower-ranked control IDs
||| 8 and 9, while the literal root projection is left untouched.
export
0 licensedPairCheckedWord : CanonicalWord pairNames pairKeys (map pairLabel pairNormalIDs) (licensedTrace licensedPairNormalPlan)
licensedPairCheckedWord = licensedPairPlanWord

export
0 licensedPairPermutation : Reorders pairNormalDomain pairNormalIDs
licensedPairPermutation = front8
  (InsertReorder (InsertReorder (InsertReorder (InsertReorder (InsertReorder
    (InsertReorder (InsertReorder (InsertReorder (InsertReorder (InsertReorder EmptyReorder OccurrenceFirst)
      OccurrenceFirst) OccurrenceFirst) OccurrenceFirst) (OccurrenceLater OccurrenceFirst))
      (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater OccurrenceFirst)))))
      (OccurrenceLater (OccurrenceLater OccurrenceFirst)))
      (OccurrenceLater (OccurrenceLater OccurrenceFirst)))
      (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater OccurrenceFirst))))))))
      (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater OccurrenceFirst))))))))
  where
    0 front8 : {tail : List Nat} -> Reorders [8,9,10,11,12,13,14,15,16,17] tail ->
      Reorders pairNormalDomain (0::1::2::3::4::5::6::7::tail)
    front8 rest = InsertReorder (InsertReorder (InsertReorder (InsertReorder (InsertReorder (InsertReorder
      (InsertReorder (InsertReorder rest OccurrenceFirst) OccurrenceFirst) OccurrenceFirst) OccurrenceFirst)
      OccurrenceFirst) OccurrenceFirst) OccurrenceFirst) OccurrenceFirst

||| Pair the genuinely classified root edges despite their different
||| physical positions on the three tapes.
export
0 licensedPairNormalRoots :
  (SameExternalOrchestration pairNames pairAB (licensedTrace licensedPairNormalPlan),
   SameExternalOrchestration pairNames pairBA (licensedTrace licensedPairNormalPlan))
licensedPairNormalRoots =
  (sameRootsFromProjection pairNames pairAB (licensedTrace licensedPairNormalPlan) (sym licensedPairPlanRoots),
   sameRootsFromProjection pairNames pairBA (licensedTrace licensedPairNormalPlan) (sym licensedPairPlanRoots))

||| The two concrete originals reach the literal same endpoint; in the
||| fixture the accepted endpoint bijection is itself the identity.
export
0 licensedPairNormalEnd : fst r220BAPlan = r213PairCut 18
licensedPairNormalEnd = Refl

private
0 certifyReady : (edge : Nat -> Nat -> Bool) -> (pool : List Nat) -> (node : Nat) ->
  allList (\from => not (edge from node)) pool = True -> ReadyIn edge pool node
certifyReady edge (from :: rest) node allGood _ Here =
  notTrueMeansFalse (edge from node) (boolAndLeft _ _ allGood)
  where
    notTrueMeansFalse : (x : Bool) -> not x = True -> x = False
    notTrueMeansFalse False _ = Refl
    notTrueMeansFalse True Refl impossible
certifyReady edge (from :: rest) node allGood other (There later) =
  certifyReady edge rest node (boolAndRight _ _ allGood) other later

private
0 chronologyCheck : (Nat -> Nat -> Bool) -> List Nat -> Bool
chronologyCheck edge [] = True
chronologyCheck edge (first :: rest) = allList (\from => not (edge from first)) (first :: rest) && chronologyCheck edge rest

private
0 certifyChronology : (edge : Nat -> Nat -> Bool) -> (ids : List Nat) -> chronologyCheck edge ids = True -> Chronology edge ids
certifyChronology edge [] _ = ChronologyEnd
certifyChronology edge (first :: rest) both = ChronologyStep
  (certifyReady edge (first :: rest) first (boolAndLeft _ _ both))
  (certifyChronology edge rest (boolAndRight _ _ both))

export
0 licensedPairChronology : Chronology pairEdge pairNormalIDs
licensedPairChronology = certifyChronology pairEdge pairNormalIDs Refl

export
0 licensedPairRootSlots : chainSlots RootChain pairNormalSlots pairNormalDomain =
  chainSlots RootChain pairNormalSlots pairNormalIDs
licensedPairRootSlots = Refl

export
0 licensedPairControlSlots : chainSlots A9Chain pairNormalSlots pairNormalDomain = [8, 9, 10, 11]
licensedPairControlSlots = Refl

export
0 licensedPairReorderedControls : chainSlots A9Chain pairNormalSlots pairNormalIDs = [10, 11, 8, 9]
licensedPairReorderedControls = Refl

export
0 licensedABSeedChronology : Chronology pairEdge pairABSeedIDs
licensedABSeedChronology = certifyChronology pairEdge pairABSeedIDs Refl
