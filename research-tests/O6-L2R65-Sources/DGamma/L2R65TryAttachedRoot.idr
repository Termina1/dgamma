module DGamma.L2R65TryAttachedRoot

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R53Publisher
import DGamma.L2R64RootFromFresh
import DGamma.L2R65ChildBirth
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ChildRelease

%default total
%unbound_implicits off

||| Try the new Root8 (not Root4) at the exact successful Child7 Remove
||| successor. Both insertion guards are observed, never assumed for an
||| arbitrary input. ATTACH membership is a separate proof on this birth.
export
0 tryAttachedRoot : {opened : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {birth : ChildBirth opened} -> {finish : OwnerFinished birth} -> (release : ChildRelease finish) ->
  Maybe (CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (MkSystemState (releaseWorld release) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells release)))
    (OInsert 8 Root (publishingRoot True)) OInsertTag)
tryAttachedRoot release = examine (provisionsDisjointFrom {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
  @{snd fixtureDictionaries} (publisherSpec True) (bindings (registry afterRemove))) Refl
  where
    afterRemove : SystemState Nat Bool (\_ => Unit) Unit String
    afterRemove = MkSystemState (releaseWorld release) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells release))

    Result : Type
    Result = CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
      afterRemove (OInsert 8 Root (publishingRoot True)) OInsertTag

    Guard : Bool -> Type
    Guard test = provisionsDisjointFrom {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
      @{snd fixtureDictionaries} (publisherSpec True) (bindings (registry afterRemove)) = test

    0 valid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} afterRemove = True
    valid = onReleaseHead (\_ => registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} afterRemove = True)
      (childRoute release) (\checked, _ => checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries)
        (ORemove 7) (MkSystemState (releaseWorld release) (releaseCells release)) afterRemove ORemoveTag checked)

    0 examine : (seen : Bool) -> (0 read : Guard seen) -> Maybe Result
    examine False read = Nothing
    examine True read = allocate (setFresh @{fst fixtureDictionaries} 8 (freshFiber (publishingRoot True) Root) (registry afterRemove)) Refl
      where
        0 allocate : (seen : Maybe (CoeffectApplied {key = Nat} {value = FiberAt Nat Bool (\_ => Unit) Unit String} (registry afterRemove))) ->
          (0 written : setFresh @{fst fixtureDictionaries} 8 (freshFiber (publishingRoot True) Root) (registry afterRemove) = seen) ->
          Maybe Result
        allocate Nothing written = Nothing
        allocate (Just applied) written =
          case rootFromFresh (fst fixtureDictionaries) (snd fixtureDictionaries) 8 (publishingRoot True)
            afterRemove valid read applied written of
            (born ** _) => Just born
