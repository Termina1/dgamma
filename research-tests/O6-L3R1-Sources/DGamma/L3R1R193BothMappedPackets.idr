module DGamma.L3R1R193BothMappedPackets

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L3R1R193OriginalPacket
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R193VestigialHistoryTransportPositive
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| A finite both-present discriminator on the actual R193 original tapes.
||| Use a new identity current map that really takes the MAPPED alternative
||| at child1 on both sides, while the independent discarded-birth evidence
||| still permits the complete two-packet disposition. These tapes are the
||| same original trace; no unequal-fiber or canonical-withdrawal claim.
export
0 l3r1R193BothMappedBothPackets :
  (current : CurrentEndpointRenaming r45NameEq r45KeyEq identityRegistrationGenerationBijection
    r193HistoricalClosedTrace r193HistoricalClosedTrace r193HistoricalTree **
   disposition : EndpointFiberRelatedModuloVestigial Nat R45Key Unit String R45Value r45NameEq r45KeyEq
    r193HistoricalTree (currentNameBijection current) 1 **
   ((case leftCurrentGenerationMapped current 1 (MkRegistrationGeneration 1 2) Refl of
       Left _ => False; Right _ => True) = True,
    (case rightCurrentGenerationMapped current 1 (MkRegistrationGeneration 1 2) Refl of
       Left _ => False; Right _ => True) = True,
    (case endpointFiberDisposition disposition of
       Right (Right (Right _)) => True; _ => False) = True))
l3r1R193BothMappedBothPackets =
  (mapped ** originalDisposition ** (Refl, Refl, Refl))
  where
    0 mapped : CurrentEndpointRenaming r45NameEq r45KeyEq identityRegistrationGenerationBijection
      r193HistoricalClosedTrace r193HistoricalClosedTrace r193HistoricalTree
    mapped = MkCurrentEndpointRenaming identityNameBijection
      (\n, fiber, found, root => Refl) (\n, fiber, found, root => Refl)
      (\n, generation, found => Right (generation ** (Refl, found)))
      (\n, generation, found => Right (generation ** (Refl, found)))

    0 originalDisposition : EndpointFiberRelatedModuloVestigial Nat R45Key Unit String R45Value r45NameEq r45KeyEq
      r193HistoricalTree (currentNameBijection mapped) 1
    originalDisposition = MkEndpointFiberRelatedModuloVestigial
      (Right (Right (Right (DPair.fst l3r1R193OriginalPacket, r193HistoricalVestigial))))
