module DGamma.CP5L3R7SharedProgramTagPositions

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7ProgramPosition
import DGamma.Metatheory
import Data.Fin
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Distinct observed tags within the SAME actual parent program come from
||| distinct static positions of the provenance members. This is a structural
||| obstruction to reading child metadata from parent-component equality
||| alone; it does not assert different catalog images or actual execution.
export
0 l3r7SharedProgramTagPositions :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} ->
  {leftActor, rightActor : name} -> {leftChild, rightChild : Component key value world error} ->
  {beforeL, beforeR : SystemState name key value world error} ->
  (yieldL : ParentRegistrationYield protocol nameEq leftActor leftChild beforeL) ->
  (yieldR : ParentRegistrationYield protocol nameEq rightActor rightChild beforeR) ->
  (0 sameParent : fiberComponent (parentFiberAtYield yieldL) = fiberComponent (parentFiberAtYield yieldR)) ->
  (0 different : Not (yieldTag yieldL = yieldTag yieldR)) ->
  (p : Fin (length (componentProgram (fiberComponent (parentFiberAtYield yieldL)))) **
   q : Fin (length (componentProgram (fiberComponent (parentFiberAtYield yieldL)))) **
     ( registrationYieldTag (index' (componentProgram (fiberComponent (parentFiberAtYield yieldL))) p) = Just (yieldTag yieldL),
       registrationYieldTag (index' (componentProgram (fiberComponent (parentFiberAtYield yieldL))) q) = Just (yieldTag yieldR),
       Not (p = q)))
l3r7SharedProgramTagPositions {key} {world} {error} {value} yieldL yieldR sameParent different =
  readBoth (fiberComponent (parentFiberAtYield yieldL)) (fiberComponent (parentFiberAtYield yieldR))
    (sourceStep yieldL) (sourceStep yieldR) (sourceBelongsToProgram yieldL) (sourceBelongsToProgram yieldR)
    (stepYieldsTag yieldL) (stepYieldsTag yieldR) sameParent
  where
    0 readBoth : (left, right : Component key value world error) ->
      (stepL : StepEffect key value world error (dependencies (componentDependencies left)) (componentProvisions left)) ->
      (stepR : StepEffect key value world error (dependencies (componentDependencies right)) (componentProvisions right)) ->
      Elem stepL (componentProgram left) -> Elem stepR (componentProgram right) ->
      registrationYieldTag stepL = Just (yieldTag yieldL) -> registrationYieldTag stepR = Just (yieldTag yieldR) ->
      left = right ->
      (p : Fin (length (componentProgram left)) ** q : Fin (length (componentProgram left)) **
        ( registrationYieldTag (index' (componentProgram left) p) = Just (yieldTag yieldL),
          registrationYieldTag (index' (componentProgram left) q) = Just (yieldTag yieldR), Not (p = q)))
    readBoth owner _ stepL stepR memberL memberR tagL tagR Refl =
      case l3r7ProgramPosition memberL of
        (p ** atP) => case l3r7ProgramPosition memberR of
          (q ** atQ) => (p ** q **
            ( trans (cong registrationYieldTag atP) tagL,
              trans (cong registrationYieldTag atQ) tagR,
              \same => different (justInjective (trans (sym (trans (cong registrationYieldTag atP) tagL))
                (trans (cong (\position => registrationYieldTag (index' (componentProgram owner) position)) same)
                  (trans (cong registrationYieldTag atQ) tagR))))))
