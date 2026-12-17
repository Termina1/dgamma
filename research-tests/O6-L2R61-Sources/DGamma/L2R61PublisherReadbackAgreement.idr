module DGamma.L2R61PublisherReadbackAgreement

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Core
import DGamma.Unified
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R53Publisher
import DGamma.L2R60PublisherOutcome
import DGamma.L2R60PublisherStageRead
import DGamma.L2R61ObservedYieldAgreement

%default total
%unbound_implicits off

||| Read the successful native publisher outcomes at two origins with the
||| same owner table. The inverse proof compares its actual applied result
||| at each probe. It does not equate undo callbacks or the yielded state.
export
0 publisherReadbackAgreement : {first, last : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {trace : Transitions first last} -> {actor : Nat} -> {key : Bool} ->
  (reads : PublisherStageRead trace actor key) -> (moved, origin : EffectState Nat Bool (\_ => Unit) Unit) ->
  (0 sameTable : effectTables moved actor = effectTables origin actor) ->
  IteratorOutcomeAgreement Nat Bool (\_ => Unit) Unit String (snd fixtureDictionaries)
    (iteratorStageOutcome (publisherStage reads) moved) (iteratorStageOutcome (publisherStage reads) origin)
publisherReadbackAgreement {actor} {key} reads moved origin sameTable = observedYieldAgreement (snd fixtureDictionaries)
  (iteratorStageOutcome (publisherStage reads) moved) (iteratorStageOutcome (publisherStage reads) origin)
  (put moved) (put origin) (undo moved) (undo origin) cont cont
  (trans (publisherStageReads reads moved) (publisherOutcomeOwnerRead actor key moved))
  (trans (publisherStageReads reads origin) (publisherOutcomeOwnerRead actor key origin)) Refl applyRelated
  where
    put : EffectState Nat Bool (\_ => Unit) Unit -> EffectState Nat Bool (\_ => Unit) Unit
    put origin = setEffectTable @{fst fixtureDictionaries} actor (ownedValues (publisherTable key)) origin

    restore : CoeffectContext Bool (\_ => Unit) -> EffectState Nat Bool (\_ => Unit) Unit -> EffectState Nat Bool (\_ => Unit) Unit
    restore table probe = setEffectTable @{fst fixtureDictionaries} actor
      (ownedValues (restrictOwnedPreservingOrder @{snd fixtureDictionaries} (publisherSpec key) table))
      (setEffectAmbient (effectAmbient probe) probe)

    undo : EffectState Nat Bool (\_ => Unit) Unit -> PartialEffectMap Nat Bool (\_ => Unit) Unit
    undo capture probe = Just (restore (effectTables capture actor) probe)

    cont : IteratorContinuation Bool (\_ => Unit) Unit String
    cont = MkIteratorContinuation {deps = []} {provision = publisherSpec key} []

    0 applyRelated : PartialMapsEquivalent (EffectStateEquivalence (snd fixtureDictionaries)) (undo moved) (undo origin)
    applyRelated probe = PartialDefined (replace
      {p = \table => EffectStateRelated (snd fixtureDictionaries)
        (restore (effectTables moved actor) probe) (restore table probe)} sameTable
      (effectStateReflexive (snd fixtureDictionaries) (restore (effectTables moved actor) probe)))
