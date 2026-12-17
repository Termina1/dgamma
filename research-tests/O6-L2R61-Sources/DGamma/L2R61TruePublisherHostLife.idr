module DGamma.L2R61TruePublisherHostLife

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R53Publisher
import DGamma.L2R60PublisherOpenedPayload
import DGamma.L2R61OwnedHostLife
import DGamma.L2R61OwnedBeginRaw
import DGamma.L2R61SharedTrueFinish

%default total
%unbound_implicits off

||| True publisher's two host rules, with a producer-owned final payload
||| and the actual installed key. The undo never appears as an equation.
export
0 truePublisherHostLife : (actor : Nat) ->
  (host : OwnedHostLife {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) actor () **
    (hostInitial host = freshFiber (publishingRoot True) Root,
     lookupBinding {key = Bool} {value = \_ => Unit} @{snd fixtureDictionaries}
       True (ownedValues (fiberTable (hostDone host))) = Just ()))
truePublisherHostLife actor = case sharedTrueFinish of
  (payload ** (raw, installed)) =>
    (MkOwnedHostLife (freshFiber (publishingRoot True) Root) (publisherOpenedCell True) payload
      (ownedBeginRaw (fst fixtureDictionaries) (snd fixtureDictionaries) actor Root
        (publisherSpec True) [publishingStep True] ()) (raw actor) ** (Refl, installed))
