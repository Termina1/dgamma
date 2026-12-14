module DGamma.L2R60OwnerTransformScript

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.Unified
import DGamma.L2R10OrdinalData
import DGamma.L2R60OwnerEffectShape
import DGamma.L2R60AdmittedOwnerTransforms
import DGamma.L2R60OwnerWriteScript
import DGamma.L2R60OwnerWriteScriptAppend

%default total
%unbound_implicits off

||| Produce the exact ordered write script for a real sequence of accepted
||| generators, including the inverse writes fixed at their captured origins.
export
0 ownerTransformScript : {first, last : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {trace : Transitions first last} -> {actor : Nat} ->
  {t : TraceEffectTransformation Nat Bool Unit String (\_ => Unit) actor trace} ->
  AdmittedOwnerTransforms t -> (script : List (CoeffectContext Bool (\_ => Unit)) **
    (state : EffectState Nat Bool (\_ => Unit) Unit) -> runTraceEffectTransformation t state = Just (applyOwnerWriteScript actor script state))
ownerTransformScript AdmitIdentity = ([] ** \_ => Refl)
ownerTransformScript (AdmitGenerator (KeepsEffect keeps)) = ([] ** keeps)
ownerTransformScript (AdmitGenerator (OverwritesEffect table writes)) = ([table] ** writes)
ownerTransformScript {actor} (AdmitCompose after before) = case ownerTransformScript after of
  (post ** runsAfter) => case ownerTransformScript before of
    (pre ** runsBefore) => (pre ++ post ** \origin => rewrite runsBefore origin in
      rewrite runsAfter (applyOwnerWriteScript actor pre origin) in rewrite ownerScriptAppend actor pre post origin in Refl)
