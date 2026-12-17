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

export
0 licensedABSeedPermutation : Reorders pairNormalDomain pairABSeedIDs
licensedABSeedPermutation = go0
  where
    0 go17 : Reorders [17] [17]
    go17 = InsertReorder EmptyReorder OccurrenceFirst
    0 go16 : Reorders [16,17] [16,17]
    go16 = InsertReorder go17 OccurrenceFirst
    0 go15 : Reorders [15,16,17] [15,16,17]
    go15 = InsertReorder go16 OccurrenceFirst
    0 go14 : Reorders [14,15,16,17] [14,15,16,17]
    go14 = InsertReorder go15 OccurrenceFirst
    0 go13 : Reorders [13,14,15,16,17] [14,13,15,16,17]
    go13 = InsertReorder go14 (OccurrenceLater OccurrenceFirst)
    0 go12 : Reorders [12,13,14,15,16,17] [14,13,15,16,12,17]
    go12 = InsertReorder go13 (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater OccurrenceFirst))))
    0 go11 : Reorders [11,12,13,14,15,16,17] [14,13,15,11,16,12,17]
    go11 = InsertReorder go12 (OccurrenceLater (OccurrenceLater (OccurrenceLater OccurrenceFirst)))
    0 go10 : Reorders [10,11,12,13,14,15,16,17] [14,13,10,15,11,16,12,17]
    go10 = InsertReorder go11 (OccurrenceLater (OccurrenceLater OccurrenceFirst))
    0 go9 : Reorders [9,10,11,12,13,14,15,16,17] [14,13,10,15,11,16,12,17,9]
    go9 = InsertReorder go10 (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater OccurrenceFirst))))))))
    0 go8 : Reorders [8,9,10,11,12,13,14,15,16,17] [14,13,10,15,11,16,12,8,17,9]
    go8 = InsertReorder go9 (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater OccurrenceFirst)))))))
    0 go7 : Reorders [7,8,9,10,11,12,13,14,15,16,17] [14,13,10,15,11,16,12,8,17,9,7]
    go7 = InsertReorder go8 (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater OccurrenceFirst))))))))))
    0 go6 : Reorders [6,7,8,9,10,11,12,13,14,15,16,17] [14,13,10,15,11,16,12,8,17,9,6,7]
    go6 = InsertReorder go7 (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater OccurrenceFirst))))))))))
    0 go5 : Reorders [5,6,7,8,9,10,11,12,13,14,15,16,17] [14,13,10,15,11,16,12,8,17,9,5,6,7]
    go5 = InsertReorder go6 (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater OccurrenceFirst))))))))))
    0 go4 : Reorders [4,5,6,7,8,9,10,11,12,13,14,15,16,17] [14,13,10,15,11,4,16,12,8,17,9,5,6,7]
    go4 = InsertReorder go5 (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater OccurrenceFirst)))))
    0 go3 : Reorders [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] [14,13,10,15,11,3,4,16,12,8,17,9,5,6,7]
    go3 = InsertReorder go4 (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater OccurrenceFirst)))))
    0 go2 : Reorders [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] [14,13,10,15,11,2,3,4,16,12,8,17,9,5,6,7]
    go2 = InsertReorder go3 (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater (OccurrenceLater OccurrenceFirst)))))
    0 go1 : Reorders [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] [1,14,13,10,15,11,2,3,4,16,12,8,17,9,5,6,7]
    go1 = InsertReorder go2 OccurrenceFirst
    0 go0 : Reorders [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] [0,1,14,13,10,15,11,2,3,4,16,12,8,17,9,5,6,7]
    go0 = InsertReorder go1 OccurrenceFirst
