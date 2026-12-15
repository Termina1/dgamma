module DGamma.R261OpeningContact

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Contact is about two physical positions on the cursor's bundled tape.
||| The block's opening must immediately follow the measured pending root.
public export
0 r261OpeningContact : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))) ->
  Dec (transitionCount (traceBeforeBlock block) = S position)
r261OpeningContact packet block = observe (decEq (transitionCount (traceBeforeBlock block))
  (S (locatedActionOrdinal (actualOccurrence (rootSite packet)))))
  where
    0 observe : Dec (transitionCount (traceBeforeBlock block) =
      S (locatedActionOrdinal (actualOccurrence (rootSite packet)))) ->
      Dec (transitionCount (traceBeforeBlock block) = S position)
    observe (Yes contact) = Yes (trans contact (cong S (actualOrdinal (rootSite packet))))
    observe (No separated) = No (\contact => separated (trans contact (sym (cong S (actualOrdinal (rootSite packet))))))
