module DGamma.R250NativeLinearizes

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250NativeSupportEdge
import Data.List
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Both actual native block words linearize Equation 62 at their shared
||| endpoint. The dependent ancestor obligation uses the real 0 -> 3 edge,
||| not vacuity; no nontrivial path can continue from actor 3.
public export
0 r250NativeLinearizes : (side : Bool) ->
  LinearizesSupport Nat R45Key Unit String R45Value r45NameEq r45KeyEq (r250Cut 12)
    (if side then [0,3,2,1] else [0,3,1,2])
r250NativeLinearizes side = choose side
  where
    0 firstEdge : {from, to : Nat} -> SupportPath r45NameEq (r250Cut 12) from to -> from = 0
    firstEdge (SupportPathOne edge) = fst (r250NativeSupportEdge edge)
    firstEdge (SupportPathMore edge farther) = fst (r250NativeSupportEdge edge)

    0 oneEdgeOrdered : (rightFirst : Bool) -> BeforeIn (the Nat 0) 3 (if rightFirst then [0,3,2,1] else [0,3,1,2])
    oneEdgeOrdered False = BeforeHere Here
    oneEdgeOrdered True = BeforeHere Here

    0 pathOrdered : (rightFirst : Bool) -> (lower, upper : Nat) -> SupportPath r45NameEq (r250Cut 12) lower upper ->
      BeforeIn lower upper (if rightFirst then [0,3,2,1] else [0,3,1,2])
    pathOrdered rightFirst lower upper (SupportPathOne edge) =
      replace {p = \source => BeforeIn source upper (if rightFirst then [0,3,2,1] else [0,3,1,2])}
        (sym (fst (r250NativeSupportEdge edge)))
        (replace {p = \target => BeforeIn 0 target (if rightFirst then [0,3,2,1] else [0,3,1,2])}
          (sym (snd (r250NativeSupportEdge edge))) (oneEdgeOrdered rightFirst))
    pathOrdered rightFirst lower upper (SupportPathMore edge farther) =
      void (noContinuation (trans (sym (snd (r250NativeSupportEdge edge))) (firstEdge farther)))
      where
        0 noContinuation : the Nat 3 = 0 -> Void
        noContinuation Refl impossible

    0 sourceSound : {actor : Nat} -> Elem actor [0,3,1,2] -> isSupported @{r45NameEq} @{r45KeyEq} actor (r250Cut 12) = True
    sourceSound {actor = Z} member = Refl
    sourceSound {actor = (S Z)} member = Refl
    sourceSound {actor = (S (S Z))} member = Refl
    sourceSound {actor = (S (S (S Z)))} member = Refl
    sourceSound {actor = (S (S (S (S farther))))} member = case member of
      Here impossible
      There Here impossible
      There (There Here) impossible
      There (There (There Here)) impossible
      There (There (There (There absent))) => absurd absent

    0 sourceComplete : (actor : Nat) -> isSupported @{r45NameEq} @{r45KeyEq} actor (r250Cut 12) = True -> Elem actor [0,3,1,2]
    sourceComplete Z supported = Here
    sourceComplete (S Z) supported = There (There Here)
    sourceComplete (S (S Z)) supported = There (There (There Here))
    sourceComplete (S (S (S Z))) supported = There Here
    sourceComplete (S (S (S (S farther)))) supported = case supported of Refl impossible

    0 sourceUnique : UniqueKeys (the (List Nat) [0,3,1,2])
    sourceUnique =
      UniqueCons (\duplicate => case duplicate of
        Here impossible
        There Here impossible
        There (There Here) impossible
        There (There (There absent)) => absurd absent)
        (UniqueCons (\duplicate => case duplicate of
          Here impossible
          There Here impossible
          There (There absent) => absurd absent)
          (UniqueCons (\duplicate => case duplicate of
            Here impossible
            There absent => absurd absent)
            (UniqueCons absurd UniqueNil)))

    0 reversedSound : {actor : Nat} -> Elem actor [0,3,2,1] -> isSupported @{r45NameEq} @{r45KeyEq} actor (r250Cut 12) = True
    reversedSound {actor = Z} member = Refl
    reversedSound {actor = (S Z)} member = Refl
    reversedSound {actor = (S (S Z))} member = Refl
    reversedSound {actor = (S (S (S Z)))} member = Refl
    reversedSound {actor = (S (S (S (S farther))))} member = case member of
      Here impossible
      There Here impossible
      There (There Here) impossible
      There (There (There Here)) impossible
      There (There (There (There absent))) => absurd absent

    0 reversedComplete : (actor : Nat) -> isSupported @{r45NameEq} @{r45KeyEq} actor (r250Cut 12) = True -> Elem actor [0,3,2,1]
    reversedComplete Z supported = Here
    reversedComplete (S Z) supported = There (There (There Here))
    reversedComplete (S (S Z)) supported = There (There Here)
    reversedComplete (S (S (S Z))) supported = There Here
    reversedComplete (S (S (S (S farther)))) supported = case supported of Refl impossible

    0 reversedUnique : UniqueKeys (the (List Nat) [0,3,2,1])
    reversedUnique =
      UniqueCons (\duplicate => case duplicate of
        Here impossible
        There Here impossible
        There (There Here) impossible
        There (There (There absent)) => absurd absent)
        (UniqueCons (\duplicate => case duplicate of
          Here impossible
          There Here impossible
          There (There absent) => absurd absent)
          (UniqueCons (\duplicate => case duplicate of
            Here impossible
            There absent => absurd absent)
            (UniqueCons absurd UniqueNil)))

    0 choose : (rightFirst : Bool) ->
      LinearizesSupport Nat R45Key Unit String R45Value r45NameEq r45KeyEq (r250Cut 12)
        (if rightFirst then [0,3,2,1] else [0,3,1,2])
    choose False = MkLinearizesSupport sourceUnique (\actor, present => sourceSound present) sourceComplete
      (\lower, upper, path, inLower, inUpper => pathOrdered False lower upper path)
    choose True = MkLinearizesSupport reversedUnique (\actor, present => reversedSound present) reversedComplete
      (\lower, upper, path, inLower, inUpper => pathOrdered True lower upper path)
