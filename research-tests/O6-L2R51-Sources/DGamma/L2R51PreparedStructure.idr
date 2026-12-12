module DGamma.L2R51PreparedStructure

import Builtin
import Prelude.Basics
import Prelude.Types
import Data.Bool
import Data.List
import Data.List.Elem
import Data.Nat
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4Support
import DGamma.CP4SupportSolution
import DGamma.L2R35LeafSuffix
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R38Root45Cells
import DGamma.L2R41Root45Health
import DGamma.L2R50SiblingContinuation
import DGamma.L2R51NativeAlignment
import DGamma.L2R51PrefixAlignment
import DGamma.L2R51SupportAtEnd

%default total
%unbound_implicits off

||| The structural fields that really survive on the prepared fixture.
||| Not a ReplayInvariantBundle: no totality or independence field.
public export
record PreparedReplayStructure {0 end : SystemState Nat Bool (\key => Unit) Unit String}
  (0 trace : Transitions (siblingState 0) end) where
  constructor MkPreparedReplayStructure
  0 preparedAligned : AlignedTransitions Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) trace
  0 preparedDiscipline : RegistrationDiscipline (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries) trace
  0 preparedInitialWellFormed : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} (siblingState 0) = True
  0 preparedInitialEmpty : bindings (registry (siblingState 0)) = []
  0 preparedFinalWellFormed : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} end = True
  0 preparedQuiet : quiet @{fst fixtureDictionaries} @{snd fixtureDictionaries} end = True
  0 preparedNoFailure : noFailedFibers end = True
  0 preparedProvenance : RegistrationProvenance (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries) trace
  0 preparedRanks : RegistryProtocolRanked (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries) end
  0 preparedParentRanks : RegistryParentRanksIncrease (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries) end
  0 preparedPrecedence : PrecedenceAcyclic (fst fixtureDictionaries) end
  0 preparedSupportWellFounded : SupportWellFounded (fst fixtureDictionaries) end
  0 preparedSupportMatchesActive : SupportMatchesActive (fst fixtureDictionaries) (snd fixtureDictionaries) end
