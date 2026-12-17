module DGamma.CP5L3R61ExchangeAtCapture

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R56ComposePath
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R57ExchangePath
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61ForwardPhysical
import DGamma.CP5L3R61ForwardTransformation
import DGamma.CP5L3R61Stage
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Exchange the selected capture over its original foreign path, keeping
||| the separate image bridge at the actual physical successor.
public export
0 l3r61ExchangeAtCapture :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (label : L3R61Forward whole) -> TraceIndependent name key world error value (forwardKeyEq label) whole ->
  {isolated : EffectState name key value world} ->
  L3R56ForeignPath (forwardKeyEq label) (forwardActor label) whole isolated
    (projectEffectState @{forwardNameEq label} (actionBeforeState (forwardOccurrence label))) ->
  (isolatedAfter : EffectState name key value world **
    (runTraceEffectTransformation (l3r61ForwardTransformation label) isolated = Just isolatedAfter,
     L3R56ForeignPath (forwardKeyEq label) (forwardActor label) whole isolatedAfter
       (projectEffectState @{forwardNameEq label} (actionAfterState (forwardOccurrence label)))))
l3r61ExchangeAtCapture label independent path =
  case l3r61ForwardPhysical label of
    (physical ** (physicalRan, physicalFrame)) =>
      case l3r57ExchangePath (forwardKeyEq label) (l3r61Stage label) independent path physicalRan of
        (image ** (ran, exchanged)) => (image ** (ran,
          l3r56ComposePath exchanged (L3R56Bridge physicalFrame L3R56Stay)))
