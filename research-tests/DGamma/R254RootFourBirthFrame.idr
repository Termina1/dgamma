module DGamma.R254RootFourBirthFrame

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O20RightOpeningTransportSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R254RootFourForeignSegment

%default total
%unbound_implicits off

||| Native owner frame from the end of the actual Root4 birth to the
||| actual cut, through the birth occurrence's own aligned Root2 suffix.
public export
0 r254RootFourBirthFrame :
  {first, early : SystemState Nat R45Key R45Value Unit String} -> (trace : Transitions first early) ->
  AlignedTransitions Nat R45Key Unit String R45Value r45NameEq r45KeyEq trace ->
  (birth : LocatedActionOccurrence (OInsert 4 Root r45Child) trace) ->
  o19ActionWord (afterActionOccurrence birth) = [LBegin 2, LAdvance 2] ->
  lookupFiber {name = Nat} {key = R45Key} {value = R45Value} {world = Unit} {error = String}
    @{r45NameEq} 4 (registry (actionAfterState birth)) =
  lookupFiber {name = Nat} {key = R45Key} {value = R45Value} {world = Unit} {error = String}
    @{r45NameEq} 4 (registry early)
r254RootFourBirthFrame trace aligned birth word =
  o20ForeignTraceOwnerFrame r45NameEq r45KeyEq 4 (afterActionOccurrence birth) continuation
    (r254RootFourForeignSegment (afterActionOccurrence birth) word)
  where
    0 continuation : AlignedTransitions Nat R45Key Unit String R45Value r45NameEq r45KeyEq (afterActionOccurrence birth)
    continuation = snd (alignedAppendSplit (MoreTransitions (locatedTransition birth) NoTransitions) (afterActionOccurrence birth)
      (snd (alignedAppendSplit (beforeActionOccurrence birth) (MoreTransitions (locatedTransition birth) (afterActionOccurrence birth))
        (replace {p = AlignedTransitions Nat R45Key Unit String R45Value r45NameEq r45KeyEq}
          (sym (actionOccurrenceDecomposition birth)) aligned))))
