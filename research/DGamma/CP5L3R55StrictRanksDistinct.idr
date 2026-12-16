module DGamma.CP5L3R55StrictRanksDistinct

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Two successful lookups at one physical cut cannot assign different
||| registration ranks to the same name.
public export
0 l3r55StrictRanksDistinct :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (protocol : RegistrationProtocol key value world error) ->
  (state : SystemState name key value world error) -> (provider, actor : name) ->
  (supplied, consumer : Fiber name key value world error) ->
  lookupFiber @{nameEq} provider (registry state) = Just supplied ->
  lookupFiber @{nameEq} actor (registry state) = Just consumer ->
  (lower, upper : Nat) ->
  registrationRank protocol (fiberComponent supplied) = Just lower ->
  registrationRank protocol (fiberComponent consumer) = Just upper ->
  LT lower upper -> Not (provider = actor)
l3r55StrictRanksDistinct nameEq protocol state provider actor supplied consumer foundP foundC lower upper rankP rankC below same =
  impossibleSelf lower (replace {p = LT lower} (sym sameRank) below)
  where
    0 impossibleSelf : (rank : Nat) -> LT rank rank -> Void
    impossibleSelf Z less impossible
    impossibleSelf (S n) (LTESucc less) = impossibleSelf n less

    0 sameFiber : supplied = consumer
    sameFiber = justInjective (trans (sym foundP)
      (trans (cong (\selected => lookupFiber @{nameEq} selected (registry state)) same) foundC))

    0 sameRank : lower = upper
    sameRank = justInjective (trans (sym rankP)
      (trans (cong (registrationRank protocol) (cong fiberComponent sameFiber)) rankC))
