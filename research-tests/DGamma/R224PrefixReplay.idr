module DGamma.R224PrefixReplay

import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.Core
import DGamma.Coeffects
import DGamma.CP5O19SurfaceSpike
import DGamma.R222MacroOccurrence
import DGamma.R222SerialCheckedReplay
import DGamma.R222SerialReplayR214
import Data.List
import Data.Nat
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Three actually evaluated adjacent slices anchored to the literal input
||| anchor. Neither the cut states nor the suffix trace are borrowed.
public export
record LiteralPrefixReplay
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, cut : SystemState name key value world error}
  (anchor : Transitions initial cut)
  (firstWord, secondWord, suffixWord : List (Action name key value world error)) where
  constructor MkLiteralPrefixReplay
  replayFirst : MacroAlignedReplay name key world error value nameEq keyEq cut firstWord
  replaySecond : MacroAlignedReplay name key world error value nameEq keyEq (alignedReplayEnd replayFirst) secondWord
  replaySuffix : MacroAlignedReplay name key world error value nameEq keyEq (alignedReplayEnd replaySecond) suffixWord
