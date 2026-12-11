module DGamma.L2R41EndpointBridge

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R5Extensional
import DGamma.L2R33EndpointRelation
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Endpoint relation and generated-registration history for one physical
||| pair. The history is indexed by the withdrawals of this endpoint value.
public export
record EndpointHistory {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key)
  {0 initial, leftEnd, rightEnd : SystemState name key value world error}
  (0 left : Transitions initial leftEnd) (0 right : Transitions initial rightEnd) where
  constructor MkEndpointHistory
  0 endpoint : CanonicalEndpointRelation name key world error value ne ke leftEnd rightEnd
  0 noWithdrawnNames : endpointWithdrawnNames endpoint = []
  0 noWithdrawnGenerations : endpointWithdrawnGenerations endpoint = []
  0 generatedHistory : CanonicalRegistrationCorrespondence left right (endpointWithdrawnGenerations endpoint)

||| The endpoint is produced by exact lookup agreement, not passed in.
||| The only transport changes the index from [] to that endpoint's list.
export
0 closeEndpointHistory : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  {0 initial, leftEnd, rightEnd : SystemState name key value world error} ->
  {0 left : Transitions initial leftEnd} -> {0 right : Transitions initial rightEnd} ->
  (0 same : RegistryExtensional name key world error value ne leftEnd rightEnd) ->
  (0 history : CanonicalRegistrationCorrespondence left right []) ->
  EndpointHistory ne ke left right
closeEndpointHistory {name} {key} {world} {error} {value} ne ke {leftEnd} {rightEnd} {left} {right} same history =
  observed (extensionalCanonicalEndpoint ne ke leftEnd rightEnd same)
    (extensionalWithdrawalLists ne ke leftEnd rightEnd same)
  where
    0 observed : (ep : CanonicalEndpointRelation name key world error value ne ke leftEnd rightEnd) ->
      (0 lists : (endpointWithdrawnNames ep = [], endpointWithdrawnGenerations ep = [])) ->
      EndpointHistory ne ke left right
    observed ep (names, generations) = MkEndpointHistory ep names generations
      (replace {p = CanonicalRegistrationCorrespondence left right} (sym generations) history)
