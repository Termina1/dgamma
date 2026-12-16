module DGamma.L2R62NoLifecycleFromOwnerWord

import Data.List
import Data.List.Elem
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R62NativeLifecycleOwners

%default total
%unbound_implicits off

||| Exclusion from the whole scanned owner word rules out every native
||| lifecycle occurrence in the original tape, not just selected hits.
export
0 noLifecycleFromOwnerWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, end : SystemState name key value world error} -> (actor : name) ->
  (steps : Transitions first end) ->
  (0 absent : Not (Elem actor (nativeLifecycleOwners steps))) -> NoLifecycleBy actor steps
noLifecycleFromOwnerWord actor NoTransitions absent = NoLifecycleByEnd
noLifecycleFromOwnerWord {name} {key} {world} {error} {value} actor (MoreTransitions step rest) absent =
  inspect (isLifecycleAction (transitionAction step)) Refl (noLifecycleFromOwnerWord actor rest)
  where
    0 sameActor : {0 a, b : SystemState name key value world error} -> (edge : Transition a b) ->
      actionOwner (transitionAction edge) = transitionActor edge
    sameActor (Fired _ _ (OInsert _ _ _) _ _) = Refl
    sameActor (Fired _ _ (ORetire _) _ _) = Refl
    sameActor (Fired _ _ (ORemove _) _ _) = Refl
    sameActor (Fired _ _ (LBegin _) _ _) = Refl
    sameActor (Fired _ _ (LAdvance _) _ _) = Refl
    sameActor (Fired _ _ (LDivert _) _ _) = Refl
    sameActor (Fired _ _ (LLeave _) _ _) = Refl
    sameActor (Fired _ _ (LUnload _) _ _) = Refl

    0 expose : (kind : Bool) -> (0 readKind : isLifecycleAction (transitionAction step) = kind) ->
      nativeLifecycleOwners (MoreTransitions step rest) =
        (if kind then actionOwner (transitionAction step) :: nativeLifecycleOwners rest else nativeLifecycleOwners rest)
    expose False readKind = rewrite readKind in Refl
    expose True readKind = rewrite readKind in Refl

    0 inspect : (kind : Bool) -> (0 readKind : isLifecycleAction (transitionAction step) = kind) ->
      (0 recurse : (0 miss : Not (Elem actor (nativeLifecycleOwners rest))) -> NoLifecycleBy actor rest) ->
      NoLifecycleBy actor (MoreTransitions step rest)
    inspect False readKind recurse = NoLifecycleByStep step rest
      (\live, _ => falseNotTrue (trans (sym readKind) live))
      (recurse (\present => absent (replace {p = Elem actor} (sym (expose False readKind)) present)))
      where
        0 falseNotTrue : False = True -> Void
        falseNotTrue Refl impossible
    inspect True readKind recurse = NoLifecycleByStep step rest
      (\_, same => absent (replace {p = Elem actor} (sym (expose True readKind))
        (replace {p = \x => Elem x (actionOwner (transitionAction step) :: nativeLifecycleOwners rest)}
          (trans (sameActor step) same) Here)))
      (recurse (\present => absent (replace {p = Elem actor} (sym (expose True readKind)) (There present))))
