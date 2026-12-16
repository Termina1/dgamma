module DGamma.CP5L3R63QuietOriginalRun

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Run
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R63OriginalRetainedRun
import DGamma.CP5L3R63QuietLetterAt
import DGamma.CP5L3R63ReadQuietLetter
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce a retained run at the literal quiet endpoint of one original,
||| with an actual Active-owner readback for every surviving letter of that
||| very word. No supplied traversal plan, peer original or ambient match.
public export
0 l3r63QuietOriginalRun :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, last : SystemState name key value world error} -> (whole : Transitions first last) ->
  (0 empty : bindings (registry first) = []) -> (aligned : AlignedTransitions name key world error value nameEq keyEq whole) ->
  TraceIndependent name key world error value keyEq whole ->
  (0 settled : quiet @{nameEq} @{keyEq} last = True) ->
  (retained : List (L3R61Forward whole) ** image : EffectState name key value world **
    (L3R62Inventory nameEq keyEq whole whole retained,
     L3R61Run whole retained (projectEffectState @{nameEq} first) image,
     EffectStateRelated keyEq image (projectEffectState @{nameEq} last),
     (letter : L3R61Forward whole) -> Elem letter retained -> L3R63QuietLetterAt nameEq keyEq whole retained letter))
l3r63QuietOriginalRun nameEq keyEq whole empty aligned independent settled =
  case l3r63OriginalRetainedRun nameEq keyEq whole empty aligned independent of
    (retained ** image ** (inventory, runs, related)) =>
      (retained ** image ** (inventory, runs, related, \letter, member =>
        l3r63ReadQuietLetter nameEq keyEq letter settled member inventory))
