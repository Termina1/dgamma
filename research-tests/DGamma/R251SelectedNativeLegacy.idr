module DGamma.R251SelectedNativeLegacy

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250PairedTape
import DGamma.R250PairedUnique
import DGamma.R251ReadJust
import DGamma.R251NativeBlocks
import DGamma.R251NativeLegacySelection
import DGamma.R251NativeLegacySuccess
import DGamma.R251NativeReplayPremises
import Data.List
import Data.Maybe

%default total
%unbound_implicits off

||| Consume the positive native selector on accepted original capital.
||| The exact Just equation pins its safety and operational certificate;
||| the certificate's output is not the independent R250 right-first tape.
public export
0 r251SelectedNativeLegacy :
  (returned : (swap : AdjacentActorOrderSwap Nat [0,3,1,2] [0,3,2,1] **
    safety : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
      (r250PairedTape False) (r251NativeBlocks False) r251NativeReplayPremises **
    OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
      (r250PairedTape False) (r251NativeBlocks False) r251NativeReplayPremises safety) **
    r251NativeLegacySelection r251NativeReplayPremises (r250PairedUnique False) = Just returned)
r251SelectedNativeLegacy =
  r251ReadJust (r251NativeLegacySelection r251NativeReplayPremises (r250PairedUnique False))
    (r251NativeLegacySuccess r251NativeReplayPremises (r250PairedUnique False))
