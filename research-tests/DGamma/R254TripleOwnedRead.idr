module DGamma.R254TripleOwnedRead

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R254OriginalChildParent
import DGamma.R254OwnedOrYielded

%default total
%unbound_implicits off

||| Refine actual ownership with the source child-parent read. Only parent
||| 0 can have a yielded registration, and that cell is Child3 at ordinal 4.
public export
0 r254TripleOwnedRead :
  (actor, position : Nat) -> (label : Action Nat R45Key R45Value Unit String) ->
  rawClosingActionAt Nat R45Key Unit String R45Value position r252TripleTape = Just label ->
  R254OwnedOrYielded actor label ->
  Either (isLifecycleAction label = True, actionOwner label = actor)
    (label = OInsert 3 (ChildOf 0) r45Child, actor = 0, position = 4)
r254TripleOwnedRead actor position label read (Left life) = Left life
r254TripleOwnedRead actor position label read (Right (child ** component ** inserted)) =
  case r254OriginalChildParent position child actor component (trans read (cong Just inserted)) of
    (ordinal, childIs, parentIs, componentIs) =>
      Right (trans inserted (trans (cong (\c => OInsert c (ChildOf actor) component) childIs)
        (trans (cong (\p => OInsert 3 (ChildOf p) component) parentIs)
          (cong (OInsert 3 (ChildOf 0)) componentIs))), parentIs, ordinal)
