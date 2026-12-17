module DGamma.CP5L3R19ComposeRight

import DGamma.CP3

%default total
%unbound_implicits off

||| Compose a right-side permutation after the input map. Inversion runs
||| the right-side inverse first, then the input inverse.
public export
l3r19ComposeRight : {name : Type} -> NameBijection name -> NameBijection name -> NameBijection name
l3r19ComposeRight old patch = MkNameBijection
  (\n => renameForward patch (renameForward old n))
  (\n => renameBackward old (renameBackward patch n))
  (\n => trans (cong (renameBackward old) (renameLeftInverse patch (renameForward old n))) (renameLeftInverse old n))
  (\n => trans (cong (renameForward patch) (renameRightInverse old (renameBackward patch n))) (renameRightInverse patch n))
