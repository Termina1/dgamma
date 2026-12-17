module DGamma.L2R66RootBirthAppend

import Data.List
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R66RootBirthNames

%default total
%unbound_implicits off

||| The physical birth word is compositional under the actual append.
export
0 rootBirthAppend : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, cut, last : SystemState name key value world error} ->
  (left : Transitions first cut) -> (right : Transitions cut last) ->
  rootBirthNames (appendTransitions left right) = rootBirthNames left ++ rootBirthNames right
rootBirthAppend NoTransitions right = Refl
rootBirthAppend (MoreTransitions (Fired _ _ (OInsert actor Root _) _ _) rest) right =
  cong (actor ::) (rootBirthAppend rest right)
rootBirthAppend (MoreTransitions (Fired _ _ (OInsert _ (ChildOf _) _) _ _) rest) right = rootBirthAppend rest right
rootBirthAppend (MoreTransitions (Fired _ _ (ORetire _) _ _) rest) right = rootBirthAppend rest right
rootBirthAppend (MoreTransitions (Fired _ _ (ORemove _) _ _) rest) right = rootBirthAppend rest right
rootBirthAppend (MoreTransitions (Fired _ _ (LBegin _) _ _) rest) right = rootBirthAppend rest right
rootBirthAppend (MoreTransitions (Fired _ _ (LAdvance _) _ _) rest) right = rootBirthAppend rest right
rootBirthAppend (MoreTransitions (Fired _ _ (LDivert _) _ _) rest) right = rootBirthAppend rest right
rootBirthAppend (MoreTransitions (Fired _ _ (LLeave _) _ _) rest) right = rootBirthAppend rest right
rootBirthAppend (MoreTransitions (Fired _ _ (LUnload _) _ _) rest) right = rootBirthAppend rest right
