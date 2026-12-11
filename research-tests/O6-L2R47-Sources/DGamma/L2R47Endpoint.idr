module DGamma.L2R47Endpoint

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import Data.Bool
import Data.Nat
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R35LeafSuffix
import DGamma.L2R33NativeCoverage
import DGamma.L2R39ReleaseCoverage
import DGamma.L2R39ParentStem
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R44CanonicalRun
import DGamma.L2R45Source
import DGamma.L2R45Call
import DGamma.L2R45Survivor
import DGamma.L2R45Roots
import DGamma.L2R35ObservedOpening
import DGamma.L2R5Extensional
import DGamma.L2R35HistoryBox
import DGamma.L2R38Root45Cells
import DGamma.L2R38FinalEndpoint
import DGamma.L2R41EndpointBridge
import DGamma.L2R41Root45Health
import DGamma.L2R47Original
import DGamma.L2R47Histories

%default total
%unbound_implicits off

||| Compare both observed actual registries pointwise, including lookup
||| failure, and compare the Unit ambient state. Not raw state equality.
export
0 actualRootEndpointLookup : RegistryExtensional Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries)
  (DPair.fst originalRoot5Life) (DPair.fst canonicalRoot5Life)
actualRootEndpointLookup = DGamma.L2R38FinalEndpoint.root45EndpointRelation originalRoot45Cells canonicalRoot45Cells

||| Both actual endpoint registries are quiet and nonfailed. No such
||| claim is made for all input schedules or all intermediate cuts.
export
0 bothFinalHealth :
  ((quiet @{fst fixtureDictionaries} @{snd fixtureDictionaries} (DPair.fst originalRoot5Life) = True,
    noFailedFibers (DPair.fst originalRoot5Life) = True),
   (quiet @{fst fixtureDictionaries} @{snd fixtureDictionaries} (DPair.fst canonicalRoot5Life) = True,
    noFailedFibers (DPair.fst canonicalRoot5Life) = True))
bothFinalHealth = (originalRoot45Health, canonicalRoot45Health)
