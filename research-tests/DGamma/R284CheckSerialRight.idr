module DGamma.R284CheckSerialRight

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.R280LeftNextCell
import DGamma.R282OARequest
import DGamma.R282OARequests
import DGamma.R284SerialRight

import DGamma.Metatheory
import DGamma.Coeffects
import DGamma.R278ExactOccurrenceSplit

%default total
%unbound_implicits off

||| Decide only whether the supplied actual original cuts form a serial
||| roster. No reached right slot or native guard success is assumed.
public export
0 r284CheckSerialRight :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  {n : Nat} -> (anchor : R282OARequest leftBlock rightBlock) ->
  (roster : R282OARequests leftBlock rightBlock n) -> Dec (R284SerialRight anchor roster)
r284CheckSerialRight _ R282NoRequests = Yes R284SerialEnd
r284CheckSerialRight anchor (R282MoreRequests candidate rest) =
  case decEq @{the (DecEq Nat) %search} (transitionCount (fst (leftNativeCut (originalRoute anchor))))
      (transitionCount (fst (leftNativeCut (originalRoute candidate)))) of
    No different => No (\witness => case witness of R284SerialNext same _ _ => different same)
    Yes same => case decEq @{the (DecEq Nat) %search} (S (transitionCount (fst (rightNativeCut (originalRoute anchor)))))
        (transitionCount (fst (rightNativeCut (originalRoute candidate)))) of
      No gap => No (\witness => case witness of R284SerialNext _ sameNext _ => gap sameNext)
      Yes serial => case r284CheckSerialRight candidate rest of
        No noTail => No (\witness => case witness of R284SerialNext _ _ validTail => noTail validTail)
        Yes validTail => Yes (R284SerialNext same serial validTail)
