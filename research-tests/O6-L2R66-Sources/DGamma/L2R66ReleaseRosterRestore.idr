module DGamma.L2R66ReleaseRosterRestore

import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Equality.Core
import Decidable.Decidable
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionCommuteCore
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R65FreshProtocol
import DGamma.L2R65OwnerArrival
import DGamma.L2R65ChildBirth
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ChildRelease
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R66DeclarationRoster
import DGamma.L2R66RosterErase
import DGamma.L2R66RosterDeleteRead
import DGamma.L2R66CheckedInsertRoster
import DGamma.L2R66CheckedLiveRoster
import DGamma.L2R66CheckedRetireRoster

%default total
%unbound_implicits off

||| Child7's native birth adds the declaration head; Finish and Retire
||| preserve that head and the rest of the roster. The indexed Remove
||| successor erases it, restoring exactly the declared roster at opening.
export
0 releaseRosterRestore : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (episode : ReleasedEpisode start provider) ->
  declarationRoster {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    (bindings (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode)))) =
  declarationRoster {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    (bindings (registry (earlyApplicationFinal (opening episode))))
releaseRosterRestore episode = trans
  (cong (declarationRoster {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit})
    (deleteBindingRuntimeBindings (fst fixtureDictionaries) 7 (releaseCells (released episode))))
  (trans (rosterDeleteRead (fst fixtureDictionaries) 7 (bindings (releaseCells (released episode))))
    (cong (rosterErase (fst fixtureDictionaries) 7)
      (trans (checkedRetireRoster (fst fixtureDictionaries) (snd fixtureDictionaries) 7
        (finishEnd (finish episode)) (MkSystemState (releaseWorld (released episode)) (releaseCells (released episode)))
        (childRetired (released episode)))
        (trans (checkedLiveRoster (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 6) LFinishTag
          (childBorn (birth episode)) (finishEnd (finish episode)) (ownerFinished (finish episode))
          (parentFiberAtYield (childYield (birth episode))) (activeOwnerRow (finish episode))
          (trans (childKeepsOwner (birth episode)) (parentFoundAtYield (childYield (birth episode))))
          (ownerReached (finish episode)))
          (checkedInsertRoster (fst fixtureDictionaries) (snd fixtureDictionaries) 7 (ChildOf 6) (anchorComponent True)
            (earlyApplicationFinal (opening episode)) (childBorn (birth episode)) (childInserted (birth episode)))))))
