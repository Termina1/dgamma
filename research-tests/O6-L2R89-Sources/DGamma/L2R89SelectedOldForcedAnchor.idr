module DGamma.L2R89SelectedOldForcedAnchor

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R7Classifier
import DGamma.L2R10OrdinalData
import DGamma.L2R12PacketContiguity
import DGamma.L2R13ForcedAnchor
import DGamma.L2R72RestoredPassage
import DGamma.L2R75OriginalMacroTrail
import DGamma.L2R89SelectedOldCatalogMember

%default total
%unbound_implicits off

||| Genuine forcing at the selected original occurrence makes its actual
||| anchor scan nonempty. No own-keyedness or phase acceptance is required.
export
0 selectedOldForcedAnchor :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (0 forced : ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual)
    (transitionCount (passagePrefix (reachedPassage actual)) + 5)) ->
  (anchor : Nat **
    (Elem (MkRootCatalogEntry (transitionCount (passagePrefix (reachedPassage actual)) + 5)
      (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)))
      (scanRootCatalog 0 (originalMacroTrail actual)),
     anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual)
       (transitionCount (passagePrefix (reachedPassage actual)) + 5) = Just anchor))
selectedOldForcedAnchor actual forced = observe observation Refl
  where
    0 moved : RootCatalogEntry Nat Bool Unit String (\_ => Unit)
    moved = MkRootCatalogEntry (transitionCount (passagePrefix (reachedPassage actual)) + 5)
      (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual))

    0 observation : Bool
    observation = any (\seed => catalogOrdinal seed <= catalogOrdinal moved &&
      keyForcedOrdinal (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual) (catalogOrdinal seed))
      (scanRootCatalog 0 (originalMacroTrail actual))

    0 observe : (seen : Bool) -> (0 exact : observation = seen) ->
      (anchor : Nat ** (Elem moved (scanRootCatalog 0 (originalMacroTrail actual)),
        anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual) (catalogOrdinal moved) = Just anchor))
    observe seen exact = case forcedAnchorJust (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual)
        (catalogOrdinal moved) seen exact
        (classifyForcedComplete (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual) moved seen exact forced) of
      (anchor ** attained) => (anchor ** (selectedOldCatalogMember actual, attained))
