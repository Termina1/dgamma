module DGamma.L2R101SelectedAtSpliceRank

import Data.List
import Data.Maybe

%default total
%unbound_implicits off

||| The selected occurrence is at the length of the actual prefix, even
||| if the same name or an identical row also appears elsewhere.
export
0 selectedAtSpliceRank : {row : Type} -> (prior : List row) -> (selected : row) -> (later : List row) ->
  head' (drop (length prior) (prior ++ selected :: later)) = Just selected
selectedAtSpliceRank [] selected later = Refl
selectedAtSpliceRank (_ :: rest) selected later = selectedAtSpliceRank rest selected later
