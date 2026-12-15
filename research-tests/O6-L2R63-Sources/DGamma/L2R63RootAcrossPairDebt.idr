module DGamma.L2R63RootAcrossPairDebt

import Data.List
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R62LifeOrderDebt
import DGamma.L2R62AdjacentLifeDebt
import DGamma.L2R63ReadyRootPriority

%default total
%unbound_implicits off

||| Whole-word score of a root crossing Begin/Advance. Charges in the
||| arbitrary prefix and suffix are accounted for by the adjacent lemma.
||| No physical scheduling or availability follows from this arithmetic.
export
0 rootAcrossPairDebt : {name, key, world, error : Type} -> {value : key -> Type} ->
  (past, tail : List (Action name key value world error)) -> (actor, root : name) ->
  (component : Component key value world error) ->
  lifeOrderDebt readyRootPriority (past ++ (LBegin actor :: LAdvance actor :: OInsert root Root component :: tail)) =
  S (S (lifeOrderDebt readyRootPriority (past ++ (OInsert root Root component :: LBegin actor :: LAdvance actor :: tail))))
rootAcrossPairDebt {name} {key} {world} {error} {value} past tail actor root component = trans
  (inside [LBegin actor] (LAdvance actor) tail Refl)
  (cong S (inside [] (LBegin actor) (LAdvance actor :: tail) Refl))
  where
    fresh : Action name key value world error
    fresh = OInsert root Root component

    0 inside : (frame : List (Action name key value world error)) -> (one : Action name key value world error) ->
      (suffix : List (Action name key value world error)) -> (0 chosen : readyRootPriority one fresh = True) ->
      lifeOrderDebt readyRootPriority (past ++ (frame ++ (one :: fresh :: suffix))) =
        S (lifeOrderDebt readyRootPriority (past ++ (frame ++ (fresh :: one :: suffix))))
    inside frame one suffix chosen = trans (cong (lifeOrderDebt readyRootPriority) (appendAssociative past frame (one :: fresh :: suffix)))
      (trans (adjacentLifeDebt readyRootPriority (past ++ frame) one fresh suffix chosen (rootNotLife one))
        (cong S (cong (lifeOrderDebt readyRootPriority) (sym (appendAssociative past frame (fresh :: one :: suffix))))))
      where
        0 rootNotLife : (other : Action name key value world error) -> readyRootPriority fresh other = False
        rootNotLife (OInsert _ Root _) = Refl
        rootNotLife (OInsert _ (ChildOf _) _) = Refl
        rootNotLife (ORetire _) = Refl
        rootNotLife (ORemove _) = Refl
        rootNotLife (LBegin _) = Refl
        rootNotLife (LAdvance _) = Refl
        rootNotLife (LDivert _) = Refl
        rootNotLife (LLeave _) = Refl
        rootNotLife (LUnload _) = Refl
