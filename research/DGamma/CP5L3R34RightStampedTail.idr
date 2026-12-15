module DGamma.CP5L3R34RightStampedTail

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33RetiredFork
import DGamma.CP5L3R34RightBirthCut
import DGamma.CP5L3R34RightBirthRows
import DGamma.CP5L3R34RightCursor
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Native generation scan from the successful Insert's successor. Both
||| advances and ORetire preserve the live environment on their own edges.
public export
0 l3r34RightStampedTail :
  GenerationTraceScan (the (DecEq Nat) %search) 6
    (advanceGenerationEnvironment @{the (DecEq Nat) %search} 5
      (OInsert 2 (ChildOf 0) (l3r7FixtureComponent 3)) (DPair.fst l3r34RightBirthCut))
    (cutTape (l3r15PopCursor (DPair.fst (DPair.snd l3r34RightBirthCut)))) 9
    [(0, MkRegistrationGeneration 0 0), (4, MkRegistrationGeneration 4 1), (2, MkRegistrationGeneration 2 5)]
l3r34RightStampedTail = move (DPair.fst l3r34RightBirthCut)
  (cutWord (l3r15PopCursor (DPair.fst (DPair.snd l3r34RightBirthCut)))) l3r34RightBirthRows
  where
    0 scan : {first, end : SystemState Nat Void (const Unit) Unit Void} ->
      {tape : Transitions first end} -> (rows : GenerationEnvironment Nat) ->
      L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search)
        [LAdvance 0, LAdvance 0, ORetire 2] tape ->
      GenerationTraceScan (the (DecEq Nat) %search) 6 rows tape 9 rows
    scan rows (L3R7CheckedNext _ tag firstStep _ tail firstTail) =
      GenerationTraceScanStep (Fired (the (DecEq Nat) %search) (the (DecEq Void) %search) (LAdvance 0) tag firstStep) tail
        (case firstTail of
          L3R7CheckedNext _ nextTag secondStep _ later secondTail =>
            GenerationTraceScanStep (Fired (the (DecEq Nat) %search) (the (DecEq Void) %search) (LAdvance 0) nextTag secondStep) later
              (case secondTail of
                L3R7CheckedNext _ retireTag retires _ rest finalTail =>
                  GenerationTraceScanStep (Fired (the (DecEq Nat) %search) (the (DecEq Void) %search) (ORetire 2) retireTag retires) rest
                    (case finalTail of L3R7CheckedEnd => GenerationTraceScanEnd)))

    0 move : {first, end : SystemState Nat Void (const Unit) Unit Void} ->
      {tape : Transitions first end} -> (rows : GenerationEnvironment Nat) ->
      L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search)
        [LAdvance 0, LAdvance 0, ORetire 2] tape ->
      (0 exact : rows = [(0, MkRegistrationGeneration 0 0), (4, MkRegistrationGeneration 4 1)]) ->
      GenerationTraceScan (the (DecEq Nat) %search) 6
        (advanceGenerationEnvironment @{the (DecEq Nat) %search} 5
          (OInsert 2 (ChildOf 0) (l3r7FixtureComponent 3)) rows) tape 9
        [(0, MkRegistrationGeneration 0 0), (4, MkRegistrationGeneration 4 1), (2, MkRegistrationGeneration 2 5)]
    move _ checked Refl = scan _ checked
