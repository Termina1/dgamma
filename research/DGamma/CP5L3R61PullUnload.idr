module DGamma.CP5L3R61PullUnload

import DGamma.Calculus
import DGamma.Core
import DGamma.CP5L3R61ExchangeForward
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Run
import DGamma.CP5L3R61RunTransport
import DGamma.CP5L3R60Unload
import DGamma.CP5L3R60UnloadTransformation
import DGamma.Metatheory
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

||| Move the actual closing operation back across the complete complementary
||| run. It is still the frozen physical-source Unload at its new input.
public export
0 l3r61PullUnload :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (keyEq : DecEq key) -> TraceIndependent name key world error value keyEq whole ->
  (closing : L3R60Unload whole) -> {letters : List (L3R61Forward whole)} ->
  (0 owners : All (\entry => Not (forwardActor entry = unloadActor closing)) letters) ->
  {source, middle, target : EffectState name key value world} ->
  L3R61Run whole letters source middle ->
  (0 ran : runTraceEffectTransformation (l3r60UnloadTransformation closing) middle = Just target) ->
  (closed : EffectState name key value world ** finalImage : EffectState name key value world **
    (runTraceEffectTransformation (l3r60UnloadTransformation closing) source = Just closed,
     L3R61Run whole letters closed finalImage,
     EffectStateRelated keyEq finalImage target))
l3r61PullUnload keyEq independent closing [] {target} L3R61Nil ran =
  (target ** target ** (ran, L3R61Nil, reflexive (EffectStateEquivalence keyEq) target))
l3r61PullUnload keyEq independent closing (apart :: owners) {source}
    (L3R61Cons {middle = targetHead} head ranHead tail) ran =
  case l3r61PullUnload keyEq independent closing owners tail ran of
    (closedTail ** finalImage ** (closingRan, shifted, tailFrame)) =>
      case l3r61ExchangeForward independent head (l3r60UnloadTransformation closing)
             apart source targetHead closedTail ranHead closingRan of
        (closed ** exchangedCorner ** (ranEarly, ranShiftedHead, cornerFrame)) =>
          case l3r61RunTransport keyEq cornerFrame shifted of
            (newImage ** (newTail, newFrame)) => (closed ** newImage **
              (ranEarly, L3R61Cons head ranShiftedHead newTail,
               transitive (EffectStateEquivalence keyEq) newFrame tailFrame))
