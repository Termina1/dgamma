module DGamma.CP5L3R44R21WordNoRetire

import DGamma.Calculus
import DGamma.CP5L3R21RetainedWord
import Data.List
import Data.List.Elem
import Data.List.Quantifiers

%default total
%unbound_implicits off

||| Both original R21 words, including the left original of R33/R35,
||| have no Retire at any physical edge, for any actor.
public export
0 l3r44R21WordNoRetire : (side : Bool) -> (actor : Nat) -> Not (Elem (ORetire actor) (l3r21RetainedWord side))
l3r44R21WordNoRetire side actor member = clash (read (quietWord side) member)
  where
    retiredAction : Action Nat Void (const Unit) Unit Void -> Bool
    retiredAction (ORetire _) = True
    retiredAction _ = False

    0 quietWord : (side : Bool) -> All (\op => retiredAction op = False) (l3r21RetainedWord side)
    quietWord False = [Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl]
    quietWord True = [Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl]

    0 read : {ops : List (Action Nat Void (const Unit) Unit Void)} ->
      {action : Action Nat Void (const Unit) Unit Void} ->
      All (\op => retiredAction op = False) ops -> Elem action ops -> retiredAction action = False
    read (evidence :: _) Here = evidence
    read (_ :: proofs) (There later) = read proofs later

    0 clash : True = False -> Void
    clash Refl impossible
