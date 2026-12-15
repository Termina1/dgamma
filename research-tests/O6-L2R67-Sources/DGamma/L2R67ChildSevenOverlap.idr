module DGamma.L2R67ChildSevenOverlap

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R6ForcedScan
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30LeafFrames
import DGamma.L2R30SourceReleaseTail
import DGamma.L2R53Publisher
import DGamma.L2R65ChildBirth
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ChildRelease
import DGamma.L2R65ReleasedLeafExact

%default total
%unbound_implicits off

||| Root8's actual requested True key is released by the installed child at
||| the exact Remove source. The ReadyLeaf owns lookup and parent evidence.
export
0 childSevenOverlap : {opened : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {birth : ChildBirth opened} -> {finish : OwnerFinished birth} -> (release : ChildRelease finish) ->
  ownChildReleaseStep (fst fixtureDictionaries) (snd fixtureDictionaries) (publishingRoot True)
    (MkSystemState (releaseWorld release) (releaseCells release)) (ORemove 7) = True
childSevenOverlap release = observedDeclaredChildRelease (fst fixtureDictionaries) (snd fixtureDictionaries)
  6 7 (publishingRoot True) (MkSystemState (releaseWorld release) (releaseCells release))
  (leafFiber (childReady release)) True (leafFound (childReady release)) (leafParent (childReady release))
  (replace {p = \fiber => Elem True (dependencies (componentProvisions (fiberComponent fiber)))}
    (sym (releasedLeafExact release)) Here) Here
