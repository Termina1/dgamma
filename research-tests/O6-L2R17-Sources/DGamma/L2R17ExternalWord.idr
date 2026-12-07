module DGamma.L2R17ExternalWord

import Builtin
import Prelude.Types
import Prelude.Interfaces
import Prelude.Basics
import Prelude.Num
import Prelude.EqOrd
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import Data.Bool
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Executable ordered root-birth projection of ACTUAL native transitions.
||| It projects births only; production SameExternalOrchestration also
||| retains root controls.
public export
rootBirthWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, finalState : SystemState name key value world error} ->
  Transitions first finalState -> List name
rootBirthWord NoTransitions = []
rootBirthWord (MoreTransitions (Fired ne ke action tag checked) rest) =
  if isExternalRootBirthAction action
    then actionOwner action :: rootBirthWord rest
    else rootBirthWord rest

||| Erased consumer of the production relation. Internal skips cannot skip
||| a root birth; a match projects the same requested action on both sides.
public export
0 sameExternalRootBirthWord :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} ->
  {leftFirst, leftLast, rightFirst, rightLast : SystemState name key value world error} ->
  {left : Transitions leftFirst leftLast} -> {right : Transitions rightFirst rightLast} ->
  SameExternalOrchestration nameEq left right -> rootBirthWord left = rootBirthWord right
sameExternalRootBirthWord relation = walk relation
  where
    0 birthWitness : {before, afterState : SystemState name key value world error} ->
      (step : Transition before afterState) -> (action : Action name key value world error) ->
      transitionAction step = action -> isExternalRootBirthAction action = True ->
      RootOrchestrationStep nameEq step
    birthWitness step (OInsert n Root component) observed yes = RootInsertStep observed
    birthWitness step (OInsert n (ChildOf parent) component) observed Refl impossible
    birthWitness step (ORetire n) observed Refl impossible
    birthWitness step (ORemove n) observed Refl impossible
    birthWitness step (LBegin n) observed Refl impossible
    birthWitness step (LAdvance n) observed Refl impossible
    birthWitness step (LDivert n) observed Refl impossible
    birthWitness step (LLeave n) observed Refl impossible
    birthWitness step (LUnload n) observed Refl impossible

    0 skipBirth : {before, middle, finalState : SystemState name key value world error} ->
      (step : Transition before middle) -> (rest : Transitions middle finalState) ->
      (RootOrchestrationStep nameEq step -> Void) ->
      rootBirthWord (MoreTransitions step rest) = rootBirthWord rest
    skipBirth (Fired ne ke action tag checked) rest notRoot =
      case the (flag : Bool ** isExternalRootBirthAction action = flag)
        (isExternalRootBirthAction action ** Refl) of
          (True ** flagIsTrue) => void
            (notRoot (birthWitness (Fired ne ke action tag checked) action Refl flagIsTrue))
          (False ** flagIsFalse) => rewrite flagIsFalse in Refl

    0 walk : {lf, ll, rf, rl : SystemState name key value world error} ->
      {lhs : Transitions lf ll} -> {rhs : Transitions rf rl} ->
      SameExternalOrchestration nameEq lhs rhs -> rootBirthWord lhs = rootBirthWord rhs
    walk SameExternalOrchestrationEnd = Refl
    walk (SkipLeftInternal step rest notRoot next) =
      trans (skipBirth step rest notRoot) (walk next)
    walk (SkipRightInternal step rest notRoot next) =
      trans (walk next) (sym (skipBirth step rest notRoot))
    walk (MatchExternalInput action
      (Fired leftNE leftKE leftAction leftTag leftChecked) leftRest leftRoot
      (Fired rightNE rightKE rightAction rightTag rightChecked) rightRest rightRoot
      leftObserved rightObserved next) =
        rewrite leftObserved in rewrite rightObserved in
          case the (flag : Bool ** isExternalRootBirthAction action = flag)
            (isExternalRootBirthAction action ** Refl) of
              (True ** flagIsTrue) => rewrite flagIsTrue in cong (actionOwner action ::) (walk next)
              (False ** flagIsFalse) => rewrite flagIsFalse in walk next
