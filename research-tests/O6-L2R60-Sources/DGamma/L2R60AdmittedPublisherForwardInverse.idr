module DGamma.L2R60AdmittedPublisherForwardInverse

import Data.List
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R60PublisherStageRead
import DGamma.L2R60PublisherGeneratorMaps
import DGamma.L2R60AdmittedOwnerTransforms

%default total
%unbound_implicits off

||| Two native generators in order. The undo may originate elsewhere;
||| this is an admitted composition, not a recovery equation at its probe.
export
0 admittedPublisherForwardInverse : {first, last : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {trace : Transitions first last} -> {actor : Nat} -> {key : Bool} ->
  (reads : PublisherStageRead trace actor key) -> (capture : EffectState Nat Bool (\_ => Unit) Unit) ->
  AdmittedOwnerTransforms (TraceCompose
    (TraceGenerator (IteratorYieldedGenerator (publisherStage reads) capture))
    (TraceGenerator (IteratorForwardGenerator (publisherStage reads))))
admittedPublisherForwardInverse reads capture = case publisherGeneratorMaps reads capture of
  (forward, inverse) => AdmitCompose (AdmitGenerator inverse) (AdmitGenerator forward)
