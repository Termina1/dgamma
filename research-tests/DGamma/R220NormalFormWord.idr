module DGamma.R220NormalFormWord

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalRootProjection
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R174O17ProvisionProtocol
import DGamma.R213ProvisionSource
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R220NormalFormTape
import DGamma.R220OrderFreeInputs
import DGamma.Section3Example
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

public export
PairSlot : Type
PairSlot = GuardSlot Nat ToyKey ToyRuntime String ToyValue

||| Slots 0–7 are literal root inputs, 8–11 order-free controls numbered by
||| reference birth/kind, 12–13 registrations, and 14–17 supported lifecycle.
public export
pairNormalFirst : PairSlot
pairNormalFirst = MkGuardSlot RootInputSlot 0 (OInsert 4 Root r174ProvisionParent)

public export
pairNormalRest : List PairSlot
pairNormalRest =
  [ MkGuardSlot RootInputSlot 0 (OInsert 0 Root r174ProvisionParent)
  , MkGuardSlot RootInputSlot 0 (OInsert 6 Root providerComponent)
  , MkGuardSlot RootInputSlot 0 (ORetire 6)
  , MkGuardSlot RootInputSlot 0 (ORemove 6)
  , MkGuardSlot RootInputSlot 0 (OInsert 2 Root providerComponent)
  , MkGuardSlot RootInputSlot 0 (ORetire 2)
  , MkGuardSlot RootInputSlot 0 (ORemove 2)
  , MkGuardSlot GeneratedControlSlot 2 (ORetire 1)
  , MkGuardSlot GeneratedControlSlot 2 (ORemove 1)
  , MkGuardSlot GeneratedControlSlot 1 (ORetire 5)
  , MkGuardSlot GeneratedControlSlot 1 (ORemove 5)
  , MkGuardSlot (RegistrationSlot 0 0) 2 (OInsert 1 (ChildOf 0) providerComponent)
  , MkGuardSlot (RegistrationSlot 4 0) 1 (OInsert 5 (ChildOf 4) providerComponent)
  , MkGuardSlot (ActivationSlot 0) 1 (LBegin 4)
  , MkGuardSlot (ActivationSlot 0) 1 (LAdvance 4)
  , MkGuardSlot (ActivationSlot 1) 2 (LBegin 0)
  , MkGuardSlot (ActivationSlot 1) 2 (LAdvance 0)
  ]

public export
pairNormalSlots : List PairSlot
pairNormalSlots = pairNormalFirst :: pairNormalRest

public export
pairNormalDomain : List Nat
pairNormalDomain = numberSlots 0 (length pairNormalSlots)

public export
pairNormalIDs : List Nat
pairNormalIDs = [0,1,2,3,4,5,6,7,14,13,10,11,15,16,12,8,9,17]

public export
pairLabel : Nat -> PairAction
pairLabel = slotLabel pairNormalFirst pairNormalRest

public export
pairEdge : Nat -> Nat -> Bool
pairEdge = guardRosterEdge pairNames pairNormalSlots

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
