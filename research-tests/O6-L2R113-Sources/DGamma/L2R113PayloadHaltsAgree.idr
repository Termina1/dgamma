module DGamma.L2R113PayloadHaltsAgree

import Data.DPair
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R111DiscoverRequestedPayload
import DGamma.L2R111RequestedPayloadResult
import DGamma.L2R112NativeInput
import DGamma.L2R112RequestPayload
import DGamma.L2R112ChildSite
import DGamma.L2R112IsPayloadRefusal
import DGamma.L2R113PayloadHalt
import DGamma.L2R113SameChildSite
import DGamma.L2R113SamePayloadHalt

%default total
%unbound_implicits off

||| Mixed halts contradict the actual Child sighting. For two refusals,
||| first align the ordinals by native insertion uniqueness, then compare
||| the literal equations of the same request, including the full answer.
export
0 payloadHaltsAgree : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
  {initial : SystemState name key value world error} -> {0 terminal : NativeInput initialName initialKey initial} ->
  (0 before, after : PayloadHalt ne ke owner child terminal) -> SamePayloadHalt before after
payloadHaltsAgree (HaltWithoutTrial _) (HaltWithoutTrial _) = ()
payloadHaltsAgree (HaltWithoutTrial absent) (HaltAtRefusal _ site _ _ _) =
  absent (actualParent site) (actualPayload site) (actualBirth site)
payloadHaltsAgree (HaltAtRefusal _ site _ _ _) (HaltWithoutTrial absent) =
  absent (actualParent site) (actualPayload site) (actualBirth site)
payloadHaltsAgree {ne} {ke} {initialName} {initialKey} {owner} {child} {terminal}
    (HaltAtRefusal j lsite left _ lread) (HaltAtRefusal k rsite right _ rread) =
  compare (sameChildSite terminal lsite rsite) right rread
  where
    0 compare : {0 other : Nat} -> (0 same : j = other) ->
      (0 answer : RequestedPayloadResult ne ke initialName initialKey owner child (availability terminal) (other + 5)) ->
      (0 read : requestPayload ne ke owner child terminal (other + 5) = answer) ->
      (aligned : j = other **
        replace {p = \at => RequestedPayloadResult ne ke initialName initialKey owner child (availability terminal) (at + 5)} aligned left = answer)
    compare Refl answer read = (Refl ** trans (sym lread) read)
