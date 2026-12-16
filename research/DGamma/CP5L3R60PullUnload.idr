module DGamma.CP5L3R60PullUnload

import DGamma.Calculus
import DGamma.Core
import DGamma.CP5L3R60ExchangeForward
import DGamma.CP5L3R60Forward
import DGamma.CP5L3R60Run
import DGamma.CP5L3R60RunTransport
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
0 l3r60PullUnload :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (keyEq : DecEq key) -> TraceIndependent name key world error value keyEq whole ->
  (closing : L3R60Unload whole) -> {letters : List (L3R60Forward whole)} ->
  (0 owners : All (\entry => Not (forwardActor entry = unloadActor closing)) letters) ->
  {source, middle, target : EffectState name key value world} ->
  L3R60Run whole letters source middle ->
  (0 ran : runTraceEffectTransformation (l3r60UnloadTransformation closing) middle = Just target) ->
  (closed : EffectState name key value world ** finalImage : EffectState name key value world **
    (runTraceEffectTransformation (l3r60UnloadTransformation closing) source = Just closed,
     L3R60Run whole letters closed finalImage,
     EffectStateRelated keyEq finalImage target))
l3r60PullUnload keyEq independent closing [] {target} L3R60Nil ran =
  (target ** target ** (ran, L3R60Nil, reflexive (EffectStateEquivalence keyEq) target))
l3r60PullUnload keyEq independent closing (apart :: owners) {source}
    (L3R60Cons {middle = targetHead} head ranHead tail) ran =
  case l3r60PullUnload keyEq independent closing owners tail ran of
    (closedTail ** finalImage ** (closingRan, shifted, tailFrame)) =>
      case l3r60ExchangeForward independent head (l3r60UnloadTransformation closing)
             apart source targetHead closedTail ranHead closingRan of
        (closed ** exchangedCorner ** (ranEarly, ranShiftedHead, cornerFrame)) =>
          case l3r60RunTransport keyEq cornerFrame shifted of
            (newImage ** (newTail, newFrame)) => (closed ** newImage **
              (ranEarly, L3R60Cons head ranShiftedHead newTail,
               transitive (EffectStateEquivalence keyEq) newFrame tailFrame))
