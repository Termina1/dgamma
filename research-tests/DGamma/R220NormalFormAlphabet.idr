module DGamma.R220NormalFormAlphabet

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.R174O17ProvisionCollisionCandidate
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
  , MkGuardSlot (RegistrationSlot 0 3) 2 (OInsert 1 (ChildOf 0) providerComponent)
  , MkGuardSlot (RegistrationSlot 4 11) 1 (OInsert 5 (ChildOf 4) providerComponent)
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

public export
pairRank : Nat -> Nat
pairRank = slotPriority pairNormalSlots
