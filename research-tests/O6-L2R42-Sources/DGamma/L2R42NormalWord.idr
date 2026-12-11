module DGamma.L2R42NormalWord

import Builtin
import Prelude.Basics
import Prelude.Types
import Control.Relation
import DGamma.L2R41ReleaseScript
import DGamma.L2R42Select
import DGamma.L2R42Synthesis
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Nat
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Nat priority with a proof that each head is below every later actor.
||| The anchor itself is intentionally not part of this ordered segment.
public export
data RankedReleaseWord : List Nat -> Type where
  RankEnd : RankedReleaseWord []
  RankFirst : {first : Nat} -> {tail : List Nat} ->
    (0 minimal : {0 item : Nat} -> (0 present : Elem item tail) -> LTE first item) ->
    (0 remaining : RankedReleaseWord tail) -> RankedReleaseWord (first :: tail)

||| Executable ordered word and moves, with rankedness erased.
public export
record RankedRelease (sourceWord : List Nat) where
  constructor MkRankedRelease
  rankedActors : List Nat
  rankProgram : ReleaseOrder sourceWord rankedActors
  0 rankedWitness : RankedReleaseWord rankedActors
