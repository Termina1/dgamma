module DGamma.L2R72DecodeNativeRelease

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R3Attached
import DGamma.L2R6ForcedScan
import DGamma.L2R7ReleaseDecode
import DGamma.L2R72NativeOverlapWitness

%default total
%unbound_implicits off

||| A true native release bit owns an actual ORemove, a source child row,
||| and a shared declaration key. This is AttachedRelease, NOT an episode
||| license, a final-release proof, or a production ATTACH occurrence.
export
0 decodeNativeRelease : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) ->
  (label : Action name key value world error) -> (hit : LocatedActionOccurrence label run) ->
  (0 accepted : ownChildReleaseStep ne ke comp (actionBeforeState hit) label = True) ->
  (actor : name ** release : DGamma.L2R3Attached.AttachedRelease name key world error value ne actor run comp **
    locatedActionOrdinal (releaseOccurrence release) = locatedActionOrdinal hit)
decodeNativeRelease ne ke comp (OInsert _ _ _) hit Refl impossible
decodeNativeRelease ne ke comp (ORetire _) hit Refl impossible
decodeNativeRelease ne ke comp (LBegin _) hit Refl impossible
decodeNativeRelease ne ke comp (LAdvance _) hit Refl impossible
decodeNativeRelease ne ke comp (LDivert _) hit Refl impossible
decodeNativeRelease ne ke comp (LLeave _) hit Refl impossible
decodeNativeRelease ne ke comp (LUnload _) hit Refl impossible
decodeNativeRelease {name} {key} {world} {error} {value} {run} ne ke comp (ORemove child) hit accepted =
  readRow (lookupFiber {name} {key} {world} {error} {value} @{ne} child (registry (actionBeforeState hit))) Refl
  where
    0 readParent : (row : Fiber name key value world error) ->
      (0 found : lookupFiber {name} {key} {world} {error} {value} @{ne} child (registry (actionBeforeState hit)) = Just row) ->
      (parent : Parent name) -> (0 read : fiberParent row = parent) ->
      (actor : name ** release : DGamma.L2R3Attached.AttachedRelease name key world error value ne actor run comp **
        locatedActionOrdinal (releaseOccurrence release) = locatedActionOrdinal hit)
    readParent row found Root read = absurd (trans (sym observed) accepted)
      where
        0 observed : ownChildReleaseStep ne ke comp (actionBeforeState hit) (ORemove child) = False
        observed = rewrite found in rewrite read in Refl
    readParent row found (ChildOf actor) read =
      case nativeOverlapWitness ke (componentProvisions (fiberComponent row)) (componentProvisions comp)
        (trans (sym observed) accepted) of
        MkSharedKey shared left right => (actor **
          DGamma.L2R3Attached.MkAttachedRelease child row hit found read shared left right ** Refl)
      where
        0 observed : ownChildReleaseStep ne ke comp (actionBeforeState hit) (ORemove child) =
          provisionOverlap @{ke} (componentProvisions (fiberComponent row)) (componentProvisions comp)
        observed = rewrite found in rewrite read in Refl

    0 readRow : (seen : Maybe (Fiber name key value world error)) ->
      (0 found : lookupFiber {name} {key} {world} {error} {value} @{ne} child (registry (actionBeforeState hit)) = seen) ->
      (actor : name ** release : DGamma.L2R3Attached.AttachedRelease name key world error value ne actor run comp **
        locatedActionOrdinal (releaseOccurrence release) = locatedActionOrdinal hit)
    readRow Nothing found = absurd (trans (sym observed) accepted)
      where
        0 observed : ownChildReleaseStep ne ke comp (actionBeforeState hit) (ORemove child) = False
        observed = rewrite found in Refl
    readRow (Just row) found = readParent row found (fiberParent row) Refl
