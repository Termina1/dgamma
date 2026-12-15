module DGamma.R252RequestedCertificate

import DGamma.CP5O19SurfaceSpike
import DGamma.R252OrderRoute

%default total
%unbound_implicits off

||| Relate every requested intermediate word to its actual certificate
||| index, not just the first and last words of the route.
public export
data R252RequestedCertificate : {name : Type} -> {before, after : List name} ->
  R252OrderRoute name before after -> CertifiedActorPermutation name before after -> Type where
  R252RequestedDone : {name : Type} -> {word : List name} ->
    R252RequestedCertificate {name} {before = word} {after = word} R252OrderDone ActorPermutationDone
  R252RequestedStep : {name : Type} -> {before, middle, after : List name} ->
    {rest : R252OrderRoute name middle after} -> {tail : CertifiedActorPermutation name middle after} ->
    {swap : AdjacentActorOrderSwap name before middle} ->
    R252RequestedCertificate rest tail ->
    R252RequestedCertificate (R252OrderNext middle rest) (ActorPermutationStep swap tail)
