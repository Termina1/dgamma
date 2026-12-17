module DGamma.R250ReducedBirthOrigins

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R249ClosingFreeDone
import DGamma.R249IdentityCanonicalEndpoint
import DGamma.R250NativeCuts
import DGamma.R250PairedTape
import DGamma.R250PairedBirth
import DGamma.R250PairedReductions
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Each actual deletion Done map has a nonempty generated occurrence
||| domain. It sends its physical child birth to the real 3@4 source.
public export
0 r250ReducedBirthOrigins : (side : Bool) ->
  (birth : LocatedGeneratedRegistration 3 0 r45Child (reducedTrace (r250PairedReductions side)) **
    (registrationGeneration (replayGeneratedRegistrationOrigin
        (reductionOccurrenceCorrespondence (r250PairedReductions side)) birth) = MkRegistrationGeneration 3 4,
     endpointWithdrawnNames (cumulativeEndpoint (r250PairedReductions side)) = [],
     endpointWithdrawnGenerations (cumulativeEndpoint (r250PairedReductions side)) = []))
r250ReducedBirthOrigins side = (fst (r250PairedBirth side) ** (snd (r250PairedBirth side), Refl, Refl))
