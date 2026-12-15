module DGamma.L2R69RoleOrderSound

import DGamma.Calculus
import DGamma.L2R32LocatedWord
import DGamma.L2R69RoleOrderOK
import DGamma.L2R69RoleRootNames
import DGamma.L2R69RootRoleMember
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Reflected ordering for the two exact observations of one role word.
||| A lifecycle at the head excludes a same-owner root in the suffix.
export
0 roleOrderSound : {name : Type} -> (ne : DecEq name) ->
  (roles : List (Maybe (Either name name))) -> (actor : name) -> (birth, life : Nat) ->
  (0 accepted : roleOrderOK ne roles = True) ->
  (0 born : wordSlot birth roles = Just (Just (Left actor))) ->
  (0 living : wordSlot life roles = Just (Just (Right actor))) -> LT birth life
roleOrderSound ne [] actor birth life accepted Refl living impossible
roleOrderSound ne (_ :: later) actor Z Z accepted born living = case trans (sym born) living of Refl impossible
roleOrderSound ne (_ :: later) actor Z (S life) accepted born living = LTESucc LTEZero
roleOrderSound ne (Nothing :: later) actor (S birth) Z accepted born Refl impossible
roleOrderSound ne (Just (Left _) :: later) actor (S birth) Z accepted born Refl impossible
roleOrderSound ne (Just (Right owner) :: later) actor (S birth) Z accepted born living =
  case living of
    Refl => void (elemDecFalseNotElem @{ne} owner (roleRootNames later)
      (noOwnBirth (elemDec @{ne} owner (roleRootNames later)) (roleOrderOK ne later) accepted)
      (rootRoleMember later birth owner born))
  where
    0 noOwnBirth : (present, ok : Bool) -> (0 evidence : (not present && ok) = True) -> present = False
    noOwnBirth False ok evidence = Refl
    noOwnBirth True ok Refl impossible
roleOrderSound ne (Nothing :: later) actor (S birth) (S life) accepted born living =
  LTESucc (roleOrderSound ne later actor birth life accepted born living)
roleOrderSound ne (Just (Left _) :: later) actor (S birth) (S life) accepted born living =
  LTESucc (roleOrderSound ne later actor birth life accepted born living)
roleOrderSound ne (Just (Right owner) :: later) actor (S birth) (S life) accepted born living =
  LTESucc (roleOrderSound ne later actor birth life
    (tailAccepted (elemDec @{ne} owner (roleRootNames later)) (roleOrderOK ne later) accepted) born living)
  where
    0 tailAccepted : (present, ok : Bool) -> (0 evidence : (not present && ok) = True) -> ok = True
    tailAccepted False ok evidence = evidence
    tailAccepted True ok Refl impossible
