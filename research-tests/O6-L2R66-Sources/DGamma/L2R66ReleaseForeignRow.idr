module DGamma.L2R66ReleaseForeignRow

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R65OwnerArrival
import DGamma.L2R65ChildBirth
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ChildRelease
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R66OpeningForeignRow
import DGamma.L2R66CheckedForeignRow

%default total
%unbound_implicits off

||| Follow a name foreign to all the episode actions. The final deletion
||| is the indexed successor in the real singleton Child7 release route.
export
0 releaseForeignRow : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (episode : ReleasedEpisode start provider) ->
  (other : Nat) -> (0 apartFour : Not (other = 4)) -> (0 apartSix : Not (other = 6)) -> (0 apartSeven : Not (other = 7)) ->
  lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    @{fst fixtureDictionaries} other (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))) =
  lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    @{fst fixtureDictionaries} other (registry start)
releaseForeignRow episode other apartFour apartSix apartSeven =
  trans (lookupDeleteOther @{fst fixtureDictionaries} other 7 apartSeven (releaseCells (released episode)))
    (trans (checkedForeignRow (fst fixtureDictionaries) (snd fixtureDictionaries) other (ORetire 7) ORetireTag
      (finishEnd (finish episode)) (MkSystemState (releaseWorld (released episode)) (releaseCells (released episode)))
      apartSeven (childRetired (released episode)))
      (trans (checkedForeignRow (fst fixtureDictionaries) (snd fixtureDictionaries) other (LAdvance 6) LFinishTag
        (childBorn (birth episode)) (finishEnd (finish episode)) apartSix (ownerFinished (finish episode)))
        (trans (checkedForeignRow (fst fixtureDictionaries) (snd fixtureDictionaries) other (OInsert 7 (ChildOf 6) (anchorComponent True))
          OInsertTag (earlyApplicationFinal (opening episode)) (childBorn (birth episode)) apartSeven (childInserted (birth episode)))
          (openingForeignRow (arrival episode) (opening episode) other apartFour apartSix))))
