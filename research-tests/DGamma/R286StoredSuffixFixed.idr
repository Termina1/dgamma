module DGamma.R286StoredSuffixFixed

import Data.List.Quantifiers
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.R282ReadScriptOrigin
import DGamma.R285StoredOrdinal
import DGamma.R286PullSuffixFixed

%default total
%unbound_implicits off

||| Read back any strictly later hit through the actual reached cursor's
||| derivation. No second occurrence or candidate image is compared.
public export
0 r286StoredSuffixFixed :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, sourceLast : SystemState name key value world error} ->
  {source : Transitions first sourceLast} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (pending : Nat) -> All (\site => LT site pending) (o19CrossingSites (cursorDerivation prior)) ->
  {action : Action name key value world error} ->
  (hit : LocatedActionOccurrence action (cursorTrace prior)) -> LT pending (locatedActionOrdinal hit) ->
  r285StoredOrdinal prior hit = locatedActionOrdinal hit
r286StoredSuffixFixed prior pending sites hit past =
  trans (r282ReadScriptOrigin (cursorDerivation prior) hit)
    (r286PullSuffixFixed pending (o19CrossingSites (cursorDerivation prior)) sites (locatedActionOrdinal hit) past)
