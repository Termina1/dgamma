module DGamma.CP5L3R46ReachedSupportActive

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorEndpoint
import DGamma.CP4Lemma70
import Decidable.Equality

%default total
%unbound_implicits off

||| Apply Lemma 70 to the actual reached, disciplined tape. Protocol ranks
||| produce precedence acyclicity; it is not an extra endpoint premise.
public export
0 l3r46ReachedSupportActive :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (state : SystemState name key value world error) ->
  (reached : ReachedFromEmpty name key world error value nameEq keyEq state) ->
  RegistrationDiscipline protocol nameEq (reachTrace reached) ->
  quiet @{nameEq} @{keyEq} state = True -> noFailedFibers state = True ->
  TraceComponentsTotal nameEq keyEq (reachTrace reached) ->
  SupportMatchesActive nameEq keyEq state
l3r46ReachedSupportActive {name} {key} {value} {world} {error} nameEq keyEq protocol state reached discipline quietEnd noFailure totality =
  supportAtQuiescenceTheoremProof name key value world error nameEq keyEq protocol state reached discipline
    (disciplinedEndpointPrecedenceAcyclic protocol nameEq keyEq state reached discipline)
    quietEnd noFailure totality
