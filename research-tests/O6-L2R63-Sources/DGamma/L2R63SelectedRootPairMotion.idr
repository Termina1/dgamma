module DGamma.L2R63SelectedRootPairMotion

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R23ChainWord
import DGamma.L2R63NativePrefixAvailability
import DGamma.L2R63FirstCompatibleCut
import DGamma.L2R63ScheduleLexLess
import DGamma.L2R63NativeScheduleRank

%default total
%unbound_implicits off

||| Restricted priority motion of one available root over one actor's
||| adjacent Begin/Advance. It requires actual tapes, physical root sites,
||| unchanged surrounding words, selected placement and a reached endpoint.
||| It is not a full native mover, nor is LAdvance alone a Finish tag.
public export
record SelectedRootPairMotion {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key) (lifePriority : name -> name -> Bool)
  {initial, oldEnd, newEnd : SystemState name key value world error}
  (oldTape : Transitions initial oldEnd) (newTape : Transitions initial newEnd)
  (actor, root : name) (component : Component key value world error)
  (oldBirth : LocatedActionOccurrence (OInsert root Root component) oldTape)
  (newBirth : LocatedActionOccurrence (OInsert root Root component) newTape) where
  constructor MkSelectedRootPairMotion
  beforeWord, afterWord : List (Action name key value world error)
  0 sourceOrder : chainWord oldTape = beforeWord ++ (LBegin actor :: LAdvance actor :: OInsert root Root component :: afterWord)
  0 targetOrder : chainWord newTape = beforeWord ++ (OInsert root Root component :: LBegin actor :: LAdvance actor :: afterWord)
  0 targetOffset : locatedActionOrdinal newBirth = length beforeWord
  0 rootMovesEarlier : LT (locatedActionOrdinal newBirth) (locatedActionOrdinal oldBirth)
  0 selectedFromSource : firstCompatibleCut ne ke component (nativePrefixAvailability (beforeActionOccurrence oldBirth)) =
    Just (locatedActionOrdinal newBirth)
  0 reachedPlacement : EarliestAvailableRootBirth name key world error value ne ke newTape root component newBirth
  0 reachedFresh : lookupFiber @{ne} {name} {key} {world} {error} {value} root (registry (actionBeforeState newBirth)) = Nothing
  0 sameEndpoint : runtimeSnapshot oldEnd = runtimeSnapshot newEnd
  0 sourceTotal : TraceComponentsTotal ne ke oldTape
  0 targetTotal : TraceComponentsTotal ne ke newTape
  0 wholeWordDescent : ScheduleLexLess (nativeScheduleRank lifePriority newTape) (nativeScheduleRank lifePriority oldTape)
