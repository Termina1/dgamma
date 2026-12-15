module DGamma.CP5L3R30CheckedEdgeMember

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5L3R7CheckedWord
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Membership in the native tape implies membership in its checked word.
public export
0 l3r30CheckedEdgeMember :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {first, end, source, target : SystemState Nat Void (const Unit) Unit Void} ->
  {ops : List (Action Nat Void (const Unit) Unit Void)} ->
  {tape : Transitions first end} -> {edge : Transition source target} ->
  L3R7CheckedWord nameEq keyEq ops tape -> OccursIn edge tape -> Elem (transitionAction edge) ops
l3r30CheckedEdgeMember L3R7CheckedEnd OccursHere impossible
l3r30CheckedEdgeMember L3R7CheckedEnd (OccursLater _) impossible
l3r30CheckedEdgeMember (L3R7CheckedNext _ _ _ _ _ _) OccursHere = Here
l3r30CheckedEdgeMember (L3R7CheckedNext _ _ _ _ _ rest) (OccursLater later) =
  There (l3r30CheckedEdgeMember rest later)
