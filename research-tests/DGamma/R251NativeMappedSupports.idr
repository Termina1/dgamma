module DGamma.R251NativeMappedSupports

import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O20AllNameSynchronizationSpike
import DGamma.CP5O20SupportedBridgeAssemblySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.Metatheory
import DGamma.R249ClosingFreeDone
import DGamma.R249FixedOrderAlreadySorted
import DGamma.R249IdentityCanonicalEndpoint
import DGamma.R250CommonPrefix
import DGamma.R250MovedSuffix
import DGamma.R250NativeCuts
import DGamma.R250NativeDoneWithBirths
import DGamma.R250NativeEdges
import DGamma.R250NativeEndCut
import DGamma.R250NativeLinearizes
import DGamma.R250NativePairedOrigins
import DGamma.R250PairedBridgeGivenBlocks
import DGamma.R250PairedCapitalGivenBlocks
import DGamma.R250PairedInputs
import DGamma.R250PairedInputsA9
import DGamma.R250PairedNoClosing
import DGamma.R250PairedPlacement
import DGamma.R250PairedReductions
import DGamma.R250PairedTape
import DGamma.R250PairedUnique
import DGamma.R250RightFirstCuts
import DGamma.R251NativeBlocks
import DGamma.R251NativeCapital
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Match actual support membership between the two native canonical
||| schedules at the same-inputs name map. This does not permute a trace.
public export
0 r251NativeMappedSupports :
  MappedCanonicalSupportOrders Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
    (r250PairedTape False) (r250PairedTape True) (currentNameBijection (endpointRenaming (fst r250PairedInputs)))
    (canonicalSchedule (r251NativeCapital False)) (canonicalSchedule (r251NativeCapital True))
r251NativeMappedSupports = MkMappedCanonicalSupportOrders
  (\selected, present => replace {p = \actor => Elem actor [0,3,2,1]}
    (sym (cong (\rho => renameForward rho selected) (snd (snd r250PairedInputs)))) (exchange [0,3] present))
  (\selected, present => replace {p = \actor => Elem actor [0,3,1,2]}
    (sym (cong (\rho => renameBackward rho selected) (snd (snd r250PairedInputs)))) (exchange [0,3] present))
  where
    0 exchange : {selected, early, late : Nat} -> (leading : List Nat) ->
      Elem selected (leading ++ [early,late]) -> Elem selected (leading ++ [late,early])
    exchange [] Here = There Here
    exchange [] (There tail) = case tail of
      Here => Here
      There absent => absurd absent
    exchange (_ :: _) Here = Here
    exchange (_ :: rest) (There tail) = There (exchange rest tail)
