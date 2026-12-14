module DGamma.CP5L3R7RetainedBornAfterUnload

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5O20RetainedClosingIndexSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Any authentic retained event of a raw parent is strictly AFTER every
||| actual Unload of that parent. In particular later retained matches cannot
||| certify a birth in this parent's preceding closed iterator interval.
export
0 l3r7RetainedBornAfterUnload :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  (event : RegistrationEvent name key world error value) ->
  (birth : ScannedRegistrationBirth name key world error value Z trace event) ->
  (0 retained : SurvivingRegistration event (afterActionOccurrence (scannedLocatedBirth birth))) ->
  (unloadAt : Nat) ->
  (0 unloadRead : rawClosingActionAt name key world error value unloadAt trace = Just (LUnload (eventParent event))) ->
  LT unloadAt (locatedActionOrdinal (scannedLocatedBirth birth))
l3r7RetainedBornAfterUnload {name} {key} {world} {error} {value}
  trace event birth retained unloadAt unloadRead =
    ordered unloadAt (locatedActionOrdinal (scannedLocatedBirth birth))
      (notSame (rawClosingActionAtLocated name key world error value trace
        (OInsert (eventChild event) (ChildOf (eventParent event)) (eventComponent event)) (scannedLocatedBirth birth)))
      noFuture
  where
    0 notSame :
      rawClosingActionAt name key world error value (locatedActionOrdinal (scannedLocatedBirth birth)) trace =
        Just (OInsert (eventChild event) (ChildOf (eventParent event)) (eventComponent event)) ->
      Not (unloadAt = locatedActionOrdinal (scannedLocatedBirth birth))
    notSame readBirth same = case justInjective (trans (sym unloadRead)
      (trans (cong (\at => rawClosingActionAt name key world error value at trace) same) readBirth)) of
        Refl impossible

    0 reject : {start, stop : SystemState name key value world error} ->
      {suffix : Transitions start stop} ->
      NoParentUnload (eventParent event) suffix -> ActionOccurs (LUnload (eventParent event)) suffix -> Void
    reject NoParentUnloadEnd occurrence impossible
    reject (NoParentUnloadStep _ _ distinct _) (ActionOccursHere _ _ exact) = distinct exact
    reject (NoParentUnloadStep _ _ _ further) (ActionOccursLater _ _ occurrence) = reject further occurrence

    0 noFuture : Not (LT (locatedActionOrdinal (scannedLocatedBirth birth)) unloadAt)
    noFuture afterBirth = reject (survivingParentEpisodeOpen retained)
      (o20UnloadBeyondBirthCut name key world error value
        (beforeActionOccurrence (scannedLocatedBirth birth))
        (locatedTransition (scannedLocatedBirth birth))
        (afterActionOccurrence (scannedLocatedBirth birth)) unloadAt (eventParent event) afterBirth
        (replace {p = \tape => rawClosingActionAt name key world error value unloadAt tape = Just (LUnload (eventParent event))}
          (sym (actionOccurrenceDecomposition (scannedLocatedBirth birth))) unloadRead))

    0 ordered : (earlier, later : Nat) -> Not (earlier = later) -> Not (LT later earlier) -> LT earlier later
    ordered Z Z distinct noLater = void (distinct Refl)
    ordered Z (S later) distinct noLater = LTESucc LTEZero
    ordered (S earlier) Z distinct noLater = void (noLater (LTESucc LTEZero))
    ordered (S earlier) (S later) distinct noLater =
      LTESucc (ordered earlier later (\same => distinct (cong S same)) (\strict => noLater (LTESucc strict)))
