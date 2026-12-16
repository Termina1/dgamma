module DGamma.L2R66ReturnedEraseTrue

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R44CanonicalRun
import DGamma.L2R53ReadySource
import DGamma.L2R66RosterHasName
import DGamma.L2R66ReturnedDecision
import DGamma.L2R66RosterErase
import DGamma.L2R66RosterDisjoint
import Data.Nat
import Decidable.Decidable
import Decidable.Equality.Core

import Data.DPair
import Data.Fin
import DGamma.CP4RuntimeBindings
import DGamma.L2R16AnchorStates
import DGamma.L2R34Native
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R45Source
import DGamma.L2R53Publisher
import DGamma.L2R66DeclarationRoster
import DGamma.L2R66OriginalDeclarations
import DGamma.L2R66SnapshotDecision

%default total
%unbound_implicits off

||| On the real return, a read-only simulation of deleting name 4 leaves
||| no True declaration. An actual checked Remove is still needed.
export
0 returnedEraseTrue : (returned : CanonicalReleaseReturn publishingReadySource) ->
  rosterDisjoint (snd fixtureDictionaries) [True] (rosterErase (fst fixtureDictionaries) 4
    (declarationRoster {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      (bindings (registry (canonicalDestination publishingReadySource returned))))) = True
returnedEraseTrue returned = returnedDecision returned
  (\rows => rosterDisjoint (snd fixtureDictionaries) [True] (rosterErase (fst fixtureDictionaries) 4 rows))
