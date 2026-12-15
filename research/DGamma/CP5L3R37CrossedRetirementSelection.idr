module DGamma.CP5L3R37CrossedRetirementSelection

import Data.List
import Data.List.Elem
import Data.Nat

%default total
%unbound_implicits off

||| Reuse a three-row observation with its last two payloads exchanged.
||| Positions are data on each side, not part of the matched payload.
public export
0 l3r37CrossedRetirementSelection :
  {payload : Type} -> {siteA, siteB, siteC : Nat} -> {a, b, c : payload} ->
  {picked : (Nat, payload)} ->
  Elem picked [(siteA, a), (siteB, b), (siteC, c)] ->
  (site : Nat ** Elem (site, snd picked) [(siteA, a), (siteB, c), (siteC, b)])
l3r37CrossedRetirementSelection {siteA} Here = (siteA ** Here)
l3r37CrossedRetirementSelection {siteC} (There Here) = (siteC ** There (There Here))
l3r37CrossedRetirementSelection {siteB} (There (There Here)) = (siteB ** There Here)
l3r37CrossedRetirementSelection (There (There (There empty))) = void (uninhabited empty)
