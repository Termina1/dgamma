module DGamma.L2R64ProviderCut

import Data.Fin
import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R24SingletonFinish
import DGamma.L2R34Native
import DGamma.L2R53Publisher
import DGamma.L2R60PublisherOpenedPayload

%default total
%unbound_implicits off

||| Root5's new literal cuts, with no Root4 row in the prefix. The Finished
||| payload is computed from its real callback, not a seeded Active cell.
||| A separate certificate authenticates the three intervening actions.
public export
providerCut : Fin 4 -> SystemState Nat Bool (\_ => Unit) Unit String
providerCut = cut
  where
    birth : SystemState Nat Bool (\_ => Unit) Unit String
    birth = MkSystemState () (insertBinding @{fst fixtureDictionaries} 5
      (freshFiber (publishingRoot False) Root) (registry (siblingState 12)) Refl)

    opened : SystemState Nat Bool (\_ => Unit) Unit String
    opened = MkSystemState () (replaceBinding @{fst fixtureDictionaries} 5
      (publisherOpenedCell False) (registry birth))

    Local : Type
    Local = LocalState Bool (\_ => Unit) Unit (publisherSpec False)

    completed : Either String (Local, Local -> Local) -> SystemState Nat Bool (\_ => Unit) Unit String
    completed (Left _) = opened
    completed (Right (next, undo)) = MkSystemState (localWorld next)
      (replaceBinding @{fst fixtureDictionaries} 5
        (finishPayloadAfterEffect (snd fixtureDictionaries) (publisherOpenedCell False) id EmptyView next undo)
        (registry opened))

    cut : Fin 4 -> SystemState Nat Bool (\_ => Unit) Unit String
    cut 0 = siblingState 12
    cut 1 = birth
    cut 2 = opened
    cut 3 = completed (runStepEffect (publishingStep False) NoDepValues
      (MkLocalState () (restrictOwnedPreservingOrder @{snd fixtureDictionaries} (publisherSpec False)
        (ownedValues (fiberTable (publisherOpenedCell False))))))
