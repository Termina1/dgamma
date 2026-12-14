module DGamma.L2R60PublisherOutcome

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R53Publisher

%default total
%unbound_implicits off

||| The publishing descriptor has no provider read. It installs its singleton
||| table and yields the restriction of the acting owner's origin table as
||| its saved inverse, even for origins outside the native reachable states.
export
0 publisherOutcomeOwnerRead : (actor : Nat) -> (key : Bool) ->
  (origin : EffectState Nat Bool (\_ => Unit) Unit) ->
  iteratorStageOutcomeComponentData (fst fixtureDictionaries) (snd fixtureDictionaries)
    actor (publishingRoot key) EmptyView (publishingStep key) [] origin =
  Just (IteratorYielded
    (setEffectTable @{fst fixtureDictionaries} actor (ownedValues (publisherTable key)) origin)
    (\probe => Just (setEffectTable @{fst fixtureDictionaries} actor
      (ownedValues (restrictOwnedPreservingOrder @{snd fixtureDictionaries} (publisherSpec key)
        (effectTables origin actor))) (setEffectAmbient (effectAmbient probe) probe)))
    (MkIteratorContinuation {deps = []} {provision = publisherSpec key} []))
publisherOutcomeOwnerRead actor key (MkEffectState () rows) = Refl
