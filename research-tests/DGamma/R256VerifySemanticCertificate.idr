module DGamma.R256VerifySemanticCertificate

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R252OrderRoute
import DGamma.R252RouteOutput
import DGamma.R252RouteRefusal
import DGamma.R256InterpretSemanticRoute
import DGamma.R256SemanticCertificate
import DGamma.R256SemanticRouteStepExact
import Decidable.Equality

%default total
%unbound_implicits off

||| Verify the structural evidence against the executable interpreter.
public export
0 r256VerifySemanticCertificate :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {before, after : List name} -> {route : R252OrderRoute name before after} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {unique : UniqueRawNameInsertions name key world error value nameEq keyEq source} ->
  {output : R252RouteOutput name key world error value protocol nameEq keyEq before after source blocks premises} ->
  R256SemanticCertificate protocol nameEq keyEq route source blocks premises unique output ->
  r256InterpretSemanticRoute protocol nameEq keyEq route source blocks premises unique = Right output
r256VerifySemanticCertificate R256SemanticDone = Refl
r256VerifySemanticCertificate {protocol} {nameEq} {keyEq} {source} {blocks} {premises} {unique}
    (R256SemanticStep {rest} swap safety step selected {suffix} verified) =
  r256SemanticRouteStepExact protocol nameEq keyEq rest source blocks premises unique swap safety step suffix
    selected (r256VerifySemanticCertificate verified)
