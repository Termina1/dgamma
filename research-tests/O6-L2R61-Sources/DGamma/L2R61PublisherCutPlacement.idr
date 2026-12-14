module DGamma.L2R61PublisherCutPlacement

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R53Publisher

%default total
%unbound_implicits off

||| Selected production placement facts, indexed by the exact reached
||| tape. This is a package for one actual birth and one actual life,
||| not CanonicalInputPlacement's universal occurrence family.
public export
record PublisherCutPlacement {first, last : SystemState Nat Bool (\_ => Unit) Unit String}
  (tape : Transitions first last) (actor : Nat) (key : Bool) (birthAt, beginAt : Nat) where
  constructor MkPublisherCutPlacement
  publisherBirthCut : LocatedActionOccurrence (OInsert actor Root (publishingRoot key)) tape
  publisherBeginCut : LocatedActionOccurrence (LBegin actor) tape
  publisherFinishCut : LocatedActionOccurrence (LAdvance actor) tape
  0 publisherBirthEarliest : EarliestAvailableRootBirth Nat Bool Unit String (\_ => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) tape actor (publishingRoot key) publisherBirthCut
  0 publisherBirthFresh : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    @{fst fixtureDictionaries} actor (registry (actionBeforeState publisherBirthCut)) = Nothing
  0 publisherBirthAt : locatedActionOrdinal publisherBirthCut = birthAt
  0 publisherBeginAt : locatedActionOrdinal publisherBeginCut = beginAt
  0 publisherFinishAt : locatedActionOrdinal publisherFinishCut = S beginAt
  0 publisherBirthBeforeBegin : LT (locatedActionOrdinal publisherBirthCut) (locatedActionOrdinal publisherBeginCut)
