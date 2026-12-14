module DGamma.L2R60AdmittedTransformsCommute

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Core
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.Unified
import DGamma.L2R10OrdinalData
import DGamma.L2R60AdmittedOwnerTransforms
import DGamma.L2R60OwnerWriteScript
import DGamma.L2R60OwnerTransformScript
import DGamma.L2R60OwnerScriptsCommute

%default total
%unbound_implicits off

||| Restricted generated-monoid commutation on an actual tape: arbitrary
||| compositions of its admitted generators at distinct physical actors.
export
0 admittedTransformsCommute : {first, last : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {trace : Transitions first last} -> {left, right : Nat} ->
  {l : TraceEffectTransformation Nat Bool Unit String (\_ => Unit) left trace} ->
  {r : TraceEffectTransformation Nat Bool Unit String (\_ => Unit) right trace} ->
  (0 apart : Not (left = right)) -> AdmittedOwnerTransforms l -> AdmittedOwnerTransforms r ->
  PartialCommute (EffectStateEquivalence (snd fixtureDictionaries)) (runTraceEffectTransformation l) (runTraceEffectTransformation r)
admittedTransformsCommute {left} {right} apart ours theirs = case ownerTransformScript ours of
  (leftScript ** runLeft) => case ownerTransformScript theirs of
    (rightScript ** runRight) => \origin => rewrite runRight origin in
      rewrite runLeft (applyOwnerWriteScript right rightScript origin) in rewrite runLeft origin in
      rewrite runRight (applyOwnerWriteScript left leftScript origin) in
      PartialDefined (ownerScriptsCommute left right apart leftScript rightScript origin)
