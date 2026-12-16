module DGamma.L2R66ClearedTrueDecision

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
import DGamma.L2R66ReturnedEraseTrue
import DGamma.L2R66PublicationRoster

%default total
%unbound_implicits off

||| The selected projected clearance now describes the actual checked
||| Remove successor, via the publication frame and the native delete edit.
export
0 clearedTrueDecision : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (controls : OldRootControls (pubEnd life)) ->
  rosterDisjoint (snd fixtureDictionaries) [True]
    (declarationRoster {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      (bindings (registry (oldCleared controls)))) = True
clearedTrueDecision returned life controls = trans
  (cong (rosterDisjoint (snd fixtureDictionaries) [True]) (clearedRoster controls))
  (trans (cong (\rows => rosterDisjoint (snd fixtureDictionaries) [True] (rosterErase (fst fixtureDictionaries) 4 rows))
    (publicationRoster life)) (returnedEraseTrue returned))
