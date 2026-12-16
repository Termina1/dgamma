module DGamma.CP5L3R35ForkRawImages

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33RetiredFork
import DGamma.CP5L3R33SameInputs
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Read the two raw images of the sole generated key from the accepted
||| input's own map identity, not from either historical birth stamp.
public export
0 l3r35ForkRawImages :
  ( 2 = renameForward (currentNameBijection (endpointRenaming (DPair.fst l3r33SameInputs))) 2,
    2 = renameBackward (currentNameBijection (endpointRenaming (DPair.fst l3r33SameInputs))) 2 )
l3r35ForkRawImages =
  ( cong (\renaming => renameForward renaming 2) (sym (fst (snd (DPair.snd l3r33SameInputs)))),
    cong (\renaming => renameBackward renaming 2) (sym (fst (snd (DPair.snd l3r33SameInputs)))) )
