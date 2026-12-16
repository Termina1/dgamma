module DGamma.L2R65ChildBlocksBeforeRemove

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorOpen
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R28BlockedInsert
import DGamma.L2R30LeafFrames
import DGamma.L2R53Publisher
import DGamma.L2R65ChildBirth
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ChildRelease
import DGamma.L2R65ReleasedLeafExact

%default total
%unbound_implicits off

||| The retired but not-yet-removed Child7 really blocks the new True
||| root. This is a declaration guard, not an installed-value assertion.
export
0 childBlocksBeforeRemove : {opened : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {birth : ChildBirth opened} -> {finish : OwnerFinished birth} -> (release : ChildRelease finish) ->
  rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) (snd fixtureDictionaries) (publishingRoot True)
    (MkSystemState (releaseWorld release) (releaseCells release)) = False
childBlocksBeforeRemove release = memberBlocksProvisions (snd fixtureDictionaries) (publisherSpec True) 7
  (leafFiber (childReady release)) (bindings (releaseCells release))
  (lookupEntryElemOpenAnchor (fst fixtureDictionaries) 7 (bindings (releaseCells release))
    (leafFiber (childReady release)) (readEntries (releaseCells release) (leafFound (childReady release))))
  (rewrite releasedLeafExact release in Refl)
  where
    0 readEntries : (cells : Registry Nat Bool (\_ => Unit) Unit String) ->
      (0 found : lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
        @{fst fixtureDictionaries} 7 cells = Just (leafFiber (childReady release))) ->
      lookupEntries {key = Nat} {value = FiberAt Nat Bool (\_ => Unit) Unit String}
        @{fst fixtureDictionaries} 7 (bindings cells) = Just (leafFiber (childReady release))
    readEntries (MkCoeffectContext entries _) found = found
