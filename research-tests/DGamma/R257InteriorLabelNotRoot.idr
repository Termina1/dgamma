module DGamma.R257InteriorLabelNotRoot

import DGamma.Calculus
import DGamma.CP3
import DGamma.R257InteriorLabel
import Decidable.Equality

%default total
%unbound_implicits off

||| Relate the conservative label classifier to CP3's actual source test.
public export
0 r257InteriorLabelNotRoot :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (source : SystemState name key value world error) ->
  (action : Action name key value world error) -> r257InteriorLabel action = True ->
  rootInputAtSource name key world error value nameEq action source = False
r257InteriorLabelNotRoot nameEq source (OInsert _ Root _) yes = case yes of Refl impossible
r257InteriorLabelNotRoot nameEq source (OInsert _ (ChildOf _) _) yes = Refl
r257InteriorLabelNotRoot nameEq source (ORetire _) yes = case yes of Refl impossible
r257InteriorLabelNotRoot nameEq source (ORemove _) yes = case yes of Refl impossible
r257InteriorLabelNotRoot nameEq source (LBegin _) yes = Refl
r257InteriorLabelNotRoot nameEq source (LAdvance _) yes = Refl
r257InteriorLabelNotRoot nameEq source (LDivert _) yes = Refl
r257InteriorLabelNotRoot nameEq source (LLeave _) yes = Refl
r257InteriorLabelNotRoot nameEq source (LUnload _) yes = Refl
