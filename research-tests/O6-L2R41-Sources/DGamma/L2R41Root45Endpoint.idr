module DGamma.L2R41Root45Endpoint

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Native
import DGamma.L2R35HistoryBox
import DGamma.L2R35LeafSuffix
import DGamma.L2R38ExactAppend
import DGamma.L2R38ReturnedRoot4At
import DGamma.L2R38ActualRoot45
import DGamma.L2R38IntegrateRoot45
import DGamma.L2R38ActualCapital45
import DGamma.L2R41EndpointBridge
import Data.DPair
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Expose the endpoint package type on the actual two stored paths
||| without restating either long path at the consumer.
public export
0 Root45EndpointAt : Root45Evidence -> Type
Root45EndpointAt (_ ** _ ** _ ** _ ** _ ** integration) = at integration
  where
    0 at : {0 aEnd, bEnd : SystemState Nat Bool (\key => Unit) Unit String} ->
      {0 left : Transitions (siblingState 0) aEnd} ->
      {0 right : Transitions (siblingState 0) bEnd} ->
      (0 pair : Root45Integration left right) -> Type
    at {left} {right} _ = EndpointHistory (fst fixtureDictionaries) (snd fixtureDictionaries) left right

||| Reuse only the endpoint observation and history of this one integration.
export
0 closeRoot45Endpoint : (0 evidence : Root45Evidence) -> Root45EndpointAt evidence
closeRoot45Endpoint (_ ** _ ** _ ** _ ** _ ** integration) = finish integration
  where
    0 finish : {0 aEnd, bEnd : SystemState Nat Bool (\key => Unit) Unit String} ->
      {0 left : Transitions (siblingState 0) aEnd} ->
      {0 right : Transitions (siblingState 0) bEnd} ->
      (0 pair : Root45Integration left right) ->
      EndpointHistory (fst fixtureDictionaries) (snd fixtureDictionaries) left right
    finish pair = closeEndpointHistory (fst fixtureDictionaries) (snd fixtureDictionaries)
      (extended45Endpoints pair) (actualGenerations (extended45History pair))

||| Closed application: the original AB and the actual returned BA of R38.
export
0 actualRoot45Endpoint : Root45EndpointAt actualIntegratedRoot45
actualRoot45Endpoint = closeRoot45Endpoint actualIntegratedRoot45
