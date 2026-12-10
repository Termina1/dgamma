module DGamma.L2R36ReachedCells

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R5Extensional
import DGamma.L2R10OrdinalData
import DGamma.L2R30ReleaseBraid
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R35ObservedOpening
import DGamma.L2R35OriginalNeutralPair
import DGamma.L2R36SiblingCells
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| On the original AB route use the original checked Begin/Finish, not
||| either a separate expected write or the replay's BA endpoint.
export
0 originalFinishedCells : SiblingFinishedCells (earlyApplicationFinal originalNeutralFinish)
originalFinishedCells = observeSiblingFinish (siblingState 14) (earlyApplicationFinal originalNeutralFinish)
  originalNeutralPair (\_ => Refl)

||| Consume the authentic route braid at the release boundary, then the
||| native lifecycle suffix indexed by that reached BA cut. The result
||| says nothing about a named expected endpoint.
export
0 reachedFinishedCells : {0 cut, end : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) (siblingState 14)} ->
  {0 reached : Transitions (siblingState 0) cut} ->
  (0 braid : ReleaseBraid {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) 1 original reached) ->
  EmptyLeafLife {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) [3] cut end -> SiblingFinishedCells end
reachedFinishedCells {cut} {end} braid replay = observeSiblingFinish cut end replay
  (\n => sym (extensionalLookup (snapshotIntoExtensional (fst fixtureDictionaries) (siblingState 14) cut (braidSnapshot braid)) n))
