module DGamma.R250PairedInputsA9

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250PairedTape
import Data.List
import Decidable.Equality
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.R250PairedInputs
import DGamma.R250PairedA9

%default total
%unbound_implicits off

||| Exact A9 now indexed by the actual CP3 same-inputs result.
public export
0 r250PairedInputsA9 : GeneratedOrchestrationMatched Nat R45Key Unit String R45Value r45NameEq
  (r250PairedTape False) (r250PairedTape True) (generatedGenerationBijection (fst r250PairedInputs))
r250PairedInputsA9 = replace {p = GeneratedOrchestrationMatched Nat R45Key Unit String R45Value r45NameEq
  (r250PairedTape False) (r250PairedTape True)} (sym (fst (snd r250PairedInputs))) r250PairedA9
