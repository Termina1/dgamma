module DGamma.R249R189OrderingFromReplay

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import DGamma.R249R189OriginalRows
import DGamma.R249R189RelatedRows
import Data.List
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Supply either actual block order's fixed support linearization. Both
||| roots are active and all rows are dependency-free roots, as read through
||| the replay controls on this very endpoint. No endpoint equality is used.
public export
0 r249R189OrderingFromReplay :
  (reversedOrder : Bool) -> (state : SystemState Nat R45Key R45Value Unit String) ->
  SupportMatchesActive r45NameEq r45KeyEq state ->
  ControlEquivalent Nat R45Key Unit String R45Value r45NameEq (restoredIndependentState 6) state ->
  LinearizesSupport Nat R45Key Unit String R45Value r45NameEq r45KeyEq state (if reversedOrder then [1,0] else [0,1])
r249R189OrderingFromReplay reversedOrder state matched controls = choose reversedOrder
  where
    0 support : (selected : Nat) -> isSupported @{r45NameEq} @{r45KeyEq} selected state = (selected == 0 || selected == 1)
    support selected = trans (matched selected)
      (trans (sym (o19SupportedActiveObserved r45NameEq selected (restoredIndependentState 6) state
        (lookupFiber @{r45NameEq} selected (registry (restoredIndependentState 6))) (lookupFiber @{r45NameEq} selected (registry state))
        Refl Refl (controlPointwise controls selected))) (snd r249R189OriginalRows selected))

    0 edgeAbsent : {lower, upper : Nat} -> SupportEdge r45NameEq state lower upper -> Void
    edgeAbsent {lower} (SupportPrecedence edge) = absurd
      (replace {p = \component => Elem (edgeKey edge) (dependencies (componentProvisions component))}
        (fst (r249R189RelatedRows state controls lower (providerFiber edge) (providerFound edge))) (providerDeclares edge))
    edgeAbsent {upper} (SupportParent edge) =
      case trans (sym (childParent edge)) (snd (r249R189RelatedRows state controls upper (childFiber edge) (childFound edge))) of
        Refl impossible

    0 pathAbsent : {lower, upper : Nat} -> SupportPath r45NameEq state lower upper -> Void
    pathAbsent (SupportPathOne edge) = edgeAbsent edge
    pathAbsent (SupportPathMore edge rest) = edgeAbsent edge

    0 notOne : Elem (the Nat 0) [1] -> Void
    notOne Here impossible
    notOne (There later) = absurd later

    0 notZero : Elem (the Nat 1) [0] -> Void
    notZero Here impossible
    notZero (There later) = absurd later

    0 members01 : {selected : Nat} -> Elem selected [0,1] -> (selected == 0 || selected == 1) = True
    members01 Here = Refl
    members01 (There rest) = singleton rest
      where
        0 singleton : {actor : Nat} -> Elem actor [1] -> (actor == 0 || actor == 1) = True
        singleton Here = Refl
        singleton (There later) = absurd later

    0 members10 : {selected : Nat} -> Elem selected [1,0] -> (selected == 0 || selected == 1) = True
    members10 Here = Refl
    members10 (There rest) = singleton rest
      where
        0 singleton : {actor : Nat} -> Elem actor [0] -> (actor == 0 || actor == 1) = True
        singleton Here = Refl
        singleton (There later) = absurd later

    0 all01 : (selected : Nat) -> (selected == 0 || selected == 1) = True -> Elem selected [0,1]
    all01 Z yes = Here
    all01 (S Z) yes = There Here
    all01 (S (S later)) yes = case yes of Refl impossible

    0 all10 : (selected : Nat) -> (selected == 0 || selected == 1) = True -> Elem selected [1,0]
    all10 Z yes = There Here
    all10 (S Z) yes = Here
    all10 (S (S later)) yes = case yes of Refl impossible

    0 choose : (reversed : Bool) -> LinearizesSupport Nat R45Key Unit String R45Value r45NameEq r45KeyEq state (if reversed then [1,0] else [0,1])
    choose False = MkLinearizesSupport (UniqueCons notOne (UniqueCons absurd UniqueNil))
      (\selected, present => trans (support selected) (members01 present))
      (\selected, supported => all01 selected (trans (sym (support selected)) supported))
      (\lower, upper, path, hasLower, hasUpper => void (pathAbsent path))
    choose True = MkLinearizesSupport (UniqueCons notZero (UniqueCons absurd UniqueNil))
      (\selected, present => trans (support selected) (members10 present))
      (\selected, supported => all10 selected (trans (sym (support selected)) supported))
      (\lower, upper, path, hasLower, hasUpper => void (pathAbsent path))
