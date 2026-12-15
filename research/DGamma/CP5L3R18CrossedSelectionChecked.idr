module DGamma.CP5L3R18CrossedSelectionChecked

import DGamma.CP3
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R12FixtureActivations
import DGamma.CP5L3R12RawDiscardIndex
import DGamma.CP5L3R18AnchorFailure
import DGamma.CP5L3R18BirthCandidate
import DGamma.CP5L3R18CrossedBirthCandidates
import DGamma.CP5L3R18CrossedSelectionReadback
import DGamma.CP5L3R18PoolMatch
import DGamma.CP5L3R18ResolveAncestry
import DGamma.CP5L3R18SelectBirthInPool
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Report a unique *pool entry* for the actual Child1 and Child3 queries.
||| Check no-match, ambiguity, missing anchor, aliasing two openings to one
||| class, and duplicate ledger key separately. Nothing asserts globally
||| unique births or chooses an endpoint renaming.
public export
0 l3r18CrossedSelectionChecked :
  ( l3r18CrossedSelectionReadback 0 = Right (L3R18OnlyInPool (1, 2)),
    l3r18CrossedSelectionReadback 1 = Right L3R18Unmatched,
    l3r18CrossedSelectionReadback 2 = Right (L3R18Ambiguous (1, 2) (1, 2) []),
    l3r18CrossedSelectionReadback 3 = Left (L3R18MissingAnchor 0 0 1),
    l3r18CrossedSelectionReadback 4 = Left (L3R18SharedClassCollision 0),
    l3r18CrossedSelectionReadback 5 = Left (L3R18DuplicateAnchor 0 0 1),
    l3r18CrossedSelectionReadback 6 = Right (L3R18OnlyInPool (3, 8)) )
l3r18CrossedSelectionChecked = (Refl, Refl, Refl, Refl, Refl, Refl, Refl)
