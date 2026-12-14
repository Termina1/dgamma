module DGamma.L2R61PublisherAfterAdmittedMove

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R60PublisherStageRead
import DGamma.L2R60AdmittedOwnerTransforms
import DGamma.L2R60OwnerWriteScript
import DGamma.L2R60OwnerScriptForeignRead
import DGamma.L2R60OwnerTransformScript
import DGamma.L2R61PublisherReadbackAgreement

%default total
%unbound_implicits off

||| Observe the actual successful leg of an admitted foreign transformation
||| and compare the publisher outcomes there and at its origin. This is a
||| checked success leg, not the general failure-aware Eq.55 telescope.
export
0 publisherAfterAdmittedMove : {first, last : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {trace : Transitions first last} -> {actor, other : Nat} -> {key : Bool} ->
  (reads : PublisherStageRead trace actor key) -> (0 apart : Not (actor = other)) ->
  (t : TraceEffectTransformation Nat Bool Unit String (\_ => Unit) other trace) ->
  (admitted : AdmittedOwnerTransforms t) -> (origin : EffectState Nat Bool (\_ => Unit) Unit) ->
  (moved : EffectState Nat Bool (\_ => Unit) Unit **
    (runTraceEffectTransformation t origin = Just moved,
     IteratorOutcomeAgreement Nat Bool (\_ => Unit) Unit String (snd fixtureDictionaries)
       (iteratorStageOutcome (publisherStage reads) moved) (iteratorStageOutcome (publisherStage reads) origin)))
publisherAfterAdmittedMove {actor} {other} reads apart t admitted origin = case ownerTransformScript admitted of
  (script ** ran) => (applyOwnerWriteScript other script origin **
    (ran origin, publisherReadbackAgreement reads (applyOwnerWriteScript other script origin) origin
      (ownerScriptForeignRead actor other apart script origin)))
