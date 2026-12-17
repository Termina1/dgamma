module DGamma.L2R70ArrivalExternal

import Data.DPair
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R53Publisher
import DGamma.L2R65ArrivalTape
import DGamma.L2R65OwnerArrival
import DGamma.L2R65YieldingOwner

%default total
%unbound_implicits off

||| Match the two genuine Root4 controls and exact Root6 component.
||| The Remove source row is derived separately by each checked Retire.
export
0 arrivalExternal : {leftStart, rightStart : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {leftProvider, rightProvider : Fiber Nat Bool (\_ => Unit) Unit String} ->
  (left : OwnerArrival leftStart leftProvider) -> (right : OwnerArrival rightStart rightProvider) ->
  (0 leftSeen : lookupFiber @{fst fixtureDictionaries} 4 (registry leftStart) = Just (freshFiber (publishingRoot True) Root)) ->
  (0 rightSeen : lookupFiber @{fst fixtureDictionaries} 4 (registry rightStart) = Just (freshFiber (publishingRoot True) Root)) ->
  SameExternalOrchestration (fst fixtureDictionaries) (arrivalTape left) (arrivalTape right)
arrivalExternal {leftStart} {rightStart} left right leftSeen rightSeen =
  case retireRow left leftSeen of
    (leftMarked ** (foundL, rootedL)) => case retireRow right rightSeen of
      (rightMarked ** (foundR, rootedR)) =>
        MatchExternalInput (ORetire 4) leftRetire _ (RootRetireStep old leftSeen Refl Refl)
          rightRetire _ (RootRetireStep old rightSeen Refl Refl) Refl Refl
          (MatchExternalInput (ORemove 4) leftRemove _ (RootRemoveStep leftMarked foundL rootedL Refl)
            rightRemove _ (RootRemoveStep rightMarked foundR rootedR Refl) Refl Refl
            (MatchExternalInput (OInsert 6 Root yieldingOwner) leftInsert NoTransitions (RootInsertStep Refl)
              rightInsert NoTransitions (RootInsertStep Refl) Refl Refl SameExternalOrchestrationEnd))
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    old : Fiber Nat Bool (\_ => Unit) Unit String
    old = freshFiber (publishingRoot True) Root

    0 retireRow : {a : St} -> {provider : Fiber Nat Bool (\_ => Unit) Unit String} ->
      (run : OwnerArrival a provider) -> (0 read : lookupFiber @{fst fixtureDictionaries} 4 (registry a) = Just old) ->
      (row : Fiber Nat Bool (\_ => Unit) Unit String **
        (lookupFiber @{fst fixtureDictionaries} 4 (registry (afterOldRetire run)) = Just row, fiberParent row = Root))
    retireRow {a} run read = oRetireResultLookup (fst fixtureDictionaries) (snd fixtureDictionaries) 4 old a
      (afterOldRetire run) ORetireTag read
      (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 4) a (afterOldRetire run) ORetireTag (oldRetired run))

    0 leftRetire : Transition leftStart (afterOldRetire left)
    leftRetire = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 4) ORetireTag (oldRetired left)

    0 rightRetire : Transition rightStart (afterOldRetire right)
    rightRetire = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 4) ORetireTag (oldRetired right)

    0 leftRemove : Transition (afterOldRetire left) (afterOldRemove left)
    leftRemove = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 4) ORemoveTag (oldRemoved left)

    0 rightRemove : Transition (afterOldRetire right) (afterOldRemove right)
    rightRemove = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 4) ORemoveTag (oldRemoved right)

    0 leftInsert : Transition (afterOldRemove left) (ownerBorn left)
    leftInsert = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 6 Root yieldingOwner) OInsertTag (ownerInserted left)

    0 rightInsert : Transition (afterOldRemove right) (ownerBorn right)
    rightInsert = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 6 Root yieldingOwner) OInsertTag (ownerInserted right)
