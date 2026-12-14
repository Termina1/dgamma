module DGamma.L2R60AdmittedOwnerTransforms

import Data.List
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R60OwnerEffectShape

%default total
%unbound_implicits off

||| A finite expression in the actual trace monoid admitting only checked
||| identity/owner-write generators. It does not assert that every iterator
||| or every transformation in the full monoid is admitted.
public export
data AdmittedOwnerTransforms : {first, last : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {trace : Transitions first last} -> {actor : Nat} ->
  TraceEffectTransformation Nat Bool Unit String (\_ => Unit) actor trace -> Type where
  AdmitIdentity : {first, last : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {trace : Transitions first last} -> {actor : Nat} -> AdmittedOwnerTransforms (TraceIdentity {actor} {trace})
  AdmitGenerator : {first, last : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {trace : Transitions first last} -> {actor : Nat} ->
    {generator : TraceEffectGenerator Nat Bool Unit String (\_ => Unit) actor trace} ->
    OwnerEffectShape actor (traceGeneratorMap generator) -> AdmittedOwnerTransforms (TraceGenerator generator)
  AdmitCompose : {first, last : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {trace : Transitions first last} -> {actor : Nat} ->
    {after, before : TraceEffectTransformation Nat Bool Unit String (\_ => Unit) actor trace} ->
    AdmittedOwnerTransforms after -> AdmittedOwnerTransforms before -> AdmittedOwnerTransforms (TraceCompose after before)
