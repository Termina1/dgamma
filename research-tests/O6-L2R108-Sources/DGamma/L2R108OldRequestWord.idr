module DGamma.L2R108OldRequestWord

import Data.List
import DGamma.Calculus

%default total
%unbound_implicits off

||| Exactly the old requested word, with the original child component.
public export
oldRequestWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  (owner, child : name) -> Component key value world error -> List (Action name key value world error, RuleTag)
oldRequestWord owner child comp =
  [(OInsert child (ChildOf owner) comp, OInsertTag), (LBegin owner, LBeginTag), (LAdvance owner, LFinishTag),
    (ORetire child, ORetireTag), (ORemove child, ORemoveTag)]
