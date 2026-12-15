module DGamma.R256CertifiedRequests

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R252OrderRoute
import DGamma.R252RequestedCertificate
import DGamma.R252RouteOutput
import DGamma.R256PrependRouteOutput
import DGamma.R256SemanticCertificate
import Decidable.Equality

%default total
%unbound_implicits off

||| Read back each requested intermediate order on the same returned route.
public export
0 r256CertifiedRequests :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {before, after : List name} -> {route : R252OrderRoute name before after} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {unique : UniqueRawNameInsertions name key world error value nameEq keyEq source} ->
  {output : R252RouteOutput name key world error value protocol nameEq keyEq before after source blocks premises} ->
  R256SemanticCertificate protocol nameEq keyEq route source blocks premises unique output ->
  R252RequestedCertificate route (routePermutation output)
r256CertifiedRequests R256SemanticDone = R252RequestedDone
r256CertifiedRequests (R256SemanticStep _ _ _ _ checked) = R252RequestedStep (r256CertifiedRequests checked)
