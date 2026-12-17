module DGamma.L2R66OpeningForeignRow

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R65YieldingOwner
import DGamma.L2R65OwnerArrival
import DGamma.L2R66CheckedForeignRow

%default total
%unbound_implicits off

||| Follow a single foreign lookup across Root4's controls, owner6's
||| birth and that owner's authentic reached opening.
export
0 openingForeignRow : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (arrived : OwnerArrival start provider) ->
  (opening : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (ownerBorn arrived) (LBegin 6) LBeginTag) -> (other : Nat) ->
  (0 apartFour : Not (other = 4)) -> (0 apartSix : Not (other = 6)) ->
  lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    @{fst fixtureDictionaries} other (registry (earlyApplicationFinal opening)) =
  lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    @{fst fixtureDictionaries} other (registry start)
openingForeignRow {start} arrived opening other apartFour apartSix =
  trans (checkedForeignRow (fst fixtureDictionaries) (snd fixtureDictionaries) other (LBegin 6) LBeginTag
    (ownerBorn arrived) (earlyApplicationFinal opening) apartSix (earlyApplicationChecked opening))
    (trans (checkedForeignRow (fst fixtureDictionaries) (snd fixtureDictionaries) other (OInsert 6 Root yieldingOwner) OInsertTag
      (afterOldRemove arrived) (ownerBorn arrived) apartSix (ownerInserted arrived))
      (trans (checkedForeignRow (fst fixtureDictionaries) (snd fixtureDictionaries) other (ORemove 4) ORemoveTag
        (afterOldRetire arrived) (afterOldRemove arrived) apartFour (oldRemoved arrived))
        (checkedForeignRow (fst fixtureDictionaries) (snd fixtureDictionaries) other (ORetire 4) ORetireTag
          start (afterOldRetire arrived) apartFour (oldRetired arrived))))
