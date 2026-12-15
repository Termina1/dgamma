module DGamma.L2R81SelectedRankRefusal

import DGamma.L2R77RankLexRefusal

%default total
%unbound_implicits off

||| Keep the original refusal vocabulary and detect just the selected
||| distance branch, including beneath successful earlier coordinates.
public export
selectedRankRefusal : RankLexRefusal -> Bool
selectedRankRefusal CatalogOrdersDiffer = False
selectedRankRefusal RankOutsideCatalog = False
selectedRankRefusal (WrongNameAtRank _ _) = False
selectedRankRefusal (EarlierDistanceChanged _ _) = False
selectedRankRefusal (SelectedDistanceNotStrict _ _) = True
selectedRankRefusal (AfterEqualDistance later) = selectedRankRefusal later
