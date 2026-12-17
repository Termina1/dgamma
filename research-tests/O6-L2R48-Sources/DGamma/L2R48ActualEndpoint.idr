module DGamma.L2R48ActualEndpoint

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
import DGamma.L2R33EndpointRelation
import DGamma.L2R35LeafSuffix
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R35ObservedOpening
import DGamma.L2R34Native
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R39ParentStem
import DGamma.L2R44CanonicalRun
import DGamma.L2R45Source
import DGamma.L2R45Call
import DGamma.L2R45Survivor
import DGamma.L2R45Roots
import DGamma.L2R47Original
import DGamma.L2R47Endpoint

%default total
%unbound_implicits off

||| The genuine production endpoint relation on the completed original
||| AB and R44-returned BA paths, from full lookup and ambient agreement.
||| No equality of registry enumeration or trace is asserted.
export
0 actualCanonicalEndpoint : CanonicalEndpointRelation Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) (DPair.fst originalRoot5Life) (DPair.fst canonicalRoot5Life)
actualCanonicalEndpoint = DGamma.L2R33EndpointRelation.extensionalCanonicalEndpoint
  (fst fixtureDictionaries) (snd fixtureDictionaries) (DPair.fst originalRoot5Life) (DPair.fst canonicalRoot5Life)
  actualRootEndpointLookup

||| Distinguish the two lists of the constructed endpoint. An empty
||| historical list is a classification of this endpoint value; pairing
||| every original generation is a separate occurrence theorem.
export
0 actualEndpointWithdrawals :
  (endpointWithdrawnNames actualCanonicalEndpoint = [], endpointWithdrawnGenerations actualCanonicalEndpoint = [])
actualEndpointWithdrawals = extensionalWithdrawalLists (fst fixtureDictionaries) (snd fixtureDictionaries)
  (DPair.fst originalRoot5Life) (DPair.fst canonicalRoot5Life) actualRootEndpointLookup
