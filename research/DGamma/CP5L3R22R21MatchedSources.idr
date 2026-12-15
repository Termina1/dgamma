module DGamma.CP5L3R22R21MatchedSources

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R21BirthCut
import DGamma.CP5L3R21FixedMaps
import DGamma.CP5L3R21LocatedBirth
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R22R21EventDescriptor
import DGamma.CP5L3R22R21ExactMatch
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5L3R22RetainedStateAtStamp
import DGamma.CP5L3R22StateAt
import DGamma.CP5L3R22StateAtSplit
import DGamma.CP5L3R22SurvivingMatch
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Identify the sources of the actual retained match with the independently
||| witnessed registration-yield sources on the same pair. This uses equality
||| of readbacks at one physical coordinate on each tape, not proof equality.
public export
0 l3r22R21MatchedSources : (fromRight : Bool) ->
  ( beforeBirth (cutL (l3r22R21ExactMatch fromRight)) = cutState (DPair.fst (DPair.snd (l3r21BirthCut False))),
    beforeBirth (cutR (l3r22R21ExactMatch fromRight)) = cutState (DPair.fst (DPair.snd (l3r21BirthCut True))) )
l3r22R21MatchedSources fromRight =
  ( justInjective (trans (sym (l3r22RetainedStateAtStamp (cutL (l3r22R21ExactMatch fromRight)))) (oldSource False)),
    justInjective (trans (sym (l3r22RetainedStateAtStamp (cutR (l3r22R21ExactMatch fromRight)))) (oldSource True)) )
  where
    0 oldSource : (side : Bool) -> l3r22StateAt (generationBirthOrdinal (eventChildGeneration (l3r22R21EventDescriptor side)))
      (cutTape (l3r21RetainedCursor side)) = Just (cutState (DPair.fst (DPair.snd (l3r21BirthCut side))))
    oldSource side = case l3r21LocatedBirth side of
      (located ** (physical, source)) => trans
        (cong2 l3r22StateAt (sym (trans physical (siteExact side))) (sym (actionOccurrenceDecomposition located)))
        (trans (l3r22StateAtSplit (beforeActionOccurrence located)
          (MoreTransitions (locatedTransition located) (afterActionOccurrence located))) (cong Just source))
      where
        0 siteExact : (side : Bool) -> (if side then 5 else 3) =
          generationBirthOrdinal (eventChildGeneration (l3r22R21EventDescriptor side))
        siteExact False = Refl
        siteExact True = Refl
