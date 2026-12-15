module DGamma.R255TripleNativePositive

import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleReplay
import DGamma.R252TripleTape
import DGamma.R252TripleUnique
import DGamma.R255CertifyTripleNative
import DGamma.R255TripleNativeCertificate

%default total
%unbound_implicits off

||| Closed two-move native certificate for the genuine R252 fixture.
||| No premise or independently supplied intermediate tape remains.
public export
0 r255TripleNativePositive : R255TripleNativeCertificate r252TripleReplay r252TripleUnique
r255TripleNativePositive = r255CertifyTripleNative r252TripleReplay r252TripleUnique
