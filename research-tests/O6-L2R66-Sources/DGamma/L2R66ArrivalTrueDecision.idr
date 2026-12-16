module DGamma.L2R66ArrivalTrueDecision

import Data.DPair
import Data.Fin
import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R34Native
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R45Source
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource

import DGamma.L2R53NativePublisher
import DGamma.L2R66OldRootControls
import DGamma.L2R66DeclarationRoster
import DGamma.L2R66RosterErase
import DGamma.L2R66RosterDisjoint
import DGamma.L2R65OwnerArrival
import DGamma.L2R66CheckedRetireRoster
import DGamma.L2R66CheckedRemoveRoster
import DGamma.L2R66ClearedTrueDecision

%default total
%unbound_implicits off

||| Re-read exactly the controls inside this arrival. No proof that its
||| state is equal to a separately produced old-control output is used.
export
0 arrivalTrueDecision : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (arrived : OwnerArrival (pubEnd life) (pubCell life)) ->
  rosterDisjoint (snd fixtureDictionaries) [True]
    (declarationRoster {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      (bindings (registry (afterOldRemove arrived)))) = True
arrivalTrueDecision returned life arrived = clearedTrueDecision returned life
  (MkOldRootControls (afterOldRetire arrived) (afterOldRemove arrived) (oldRetired arrived) (oldRemoved arrived)
    (trans (checkedRemoveRoster (fst fixtureDictionaries) (snd fixtureDictionaries) 4
      (afterOldRetire arrived) (afterOldRemove arrived) (oldRemoved arrived))
      (cong (rosterErase (fst fixtureDictionaries) 4)
        (checkedRetireRoster (fst fixtureDictionaries) (snd fixtureDictionaries) 4
          (pubEnd life) (afterOldRetire arrived) (oldRetired arrived)))))
