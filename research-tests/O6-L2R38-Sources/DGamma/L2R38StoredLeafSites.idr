module DGamma.L2R38StoredLeafSites

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R36ChildSites
import DGamma.L2R36InputCursor
import DGamma.L2R38ExactAppend
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the public append equations to locate both physical edges of the
||| same singleton suffix in *each stored cursor path*. The positions
||| come from the checked suffix constructors, not an action-word test.
export
0 pairedStoredLeafSites : {actor : Nat} ->
  {0 aCut, bCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} ->
  {0 reached : Transitions (siblingState 0) bCut} ->
  (step : PhysicalLeafAppend actor original reached) ->
  (LocatedActionOccurrence (LBegin actor) (leftInputTrace (inputCursor (appendedExact step))),
   LocatedActionOccurrence (LAdvance actor) (leftInputTrace (inputCursor (appendedExact step))),
   LocatedActionOccurrence (LBegin actor) (rightInputTrace (inputCursor (appendedExact step))),
   LocatedActionOccurrence (LAdvance actor) (rightInputTrace (inputCursor (appendedExact step))))
pairedStoredLeafSites {actor} {original} {reached} step =
  (replace {p = LocatedActionOccurrence (LBegin actor)} (sym (exactInputLeft (appendedExact step)))
     (singletonLeafOpeningSite (fst fixtureDictionaries) (snd fixtureDictionaries) actor original (originalLeaf step)),
   replace {p = LocatedActionOccurrence (LAdvance actor)} (sym (exactInputLeft (appendedExact step)))
     (singletonLeafFinishSite (fst fixtureDictionaries) (snd fixtureDictionaries) actor original (originalLeaf step)),
   replace {p = LocatedActionOccurrence (LBegin actor)} (sym (exactInputRight (appendedExact step)))
     (singletonLeafOpeningSite (fst fixtureDictionaries) (snd fixtureDictionaries) actor reached (reachedLeaf step)),
   replace {p = LocatedActionOccurrence (LAdvance actor)} (sym (exactInputRight (appendedExact step)))
     (singletonLeafFinishSite (fst fixtureDictionaries) (snd fixtureDictionaries) actor reached (reachedLeaf step)))
