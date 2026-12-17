module DGamma.R257InteriorLabel

import DGamma.Calculus

%default total
%unbound_implicits off

||| Sufficient, state-independent no-root-input fragment of CP3's check.
||| Retire and Remove are not classified here (they depend on the source row).
public export
r257InteriorLabel : {name, key, world, error : Type} -> {value : key -> Type} -> Action name key value world error -> Bool
r257InteriorLabel (OInsert _ Root _) = False
r257InteriorLabel (OInsert _ (ChildOf _) _) = True
r257InteriorLabel (ORetire _) = False
r257InteriorLabel (ORemove _) = False
r257InteriorLabel (LBegin _) = True
r257InteriorLabel (LAdvance _) = True
r257InteriorLabel (LDivert _) = True
r257InteriorLabel (LLeave _) = True
r257InteriorLabel (LUnload _) = True
