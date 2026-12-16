module DGamma.R285PhysicalAttempt

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R281ReachedOARefusal
import DGamma.R284CertifiedOA
import DGamma.R285StoredOrdinal

%default total
%unbound_implicits off

||| One physical attempt on the current tape. In the non-end case the
||| next hit is necessarily adjacent and the scope check is on its original
||| pullback. A native refusal still names the actual pair that was tried.
public export
0 R285PhysicalAttempt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  {leftAction : Action name key value world error} ->
  (left : LocatedActionOccurrence leftAction (cursorTrace prior)) ->
  (rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) -> Type
R285PhysicalAttempt {name} {key} {world} {error} {value} {nameEq} {keyEq} {rightOwner} prior left rightBlock =
  Either (S (locatedActionOrdinal left) = transitionCount (cursorTrace prior))
    (rightAction : Action name key value world error **
      right : LocatedActionOccurrence rightAction (cursorTrace prior) **
      (locatedActionOrdinal right = S (locatedActionOrdinal left),
       Either
         (Either (LT (r285StoredOrdinal prior right) (transitionCount (traceBeforeBlock rightBlock)))
                 (LTE (transitionCount (traceBeforeBlock rightBlock) + actorBlockTransitionCount rightBlock)
                      (r285StoredOrdinal prior right)))
         (offset : Nat ** (LTE (S offset) (actorBlockTransitionCount rightBlock),
           transitionCount (traceBeforeBlock rightBlock) + offset = r285StoredOrdinal prior right,
           Either (R281ReachedOARefusal nameEq keyEq left right rightOwner)
                  (R284CertifiedOA prior left right rightOwner)))))
