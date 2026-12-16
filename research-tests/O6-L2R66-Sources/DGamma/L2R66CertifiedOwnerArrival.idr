module DGamma.L2R66CertifiedOwnerArrival

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R53NativePublisher
import DGamma.L2R64FalseObserver
import DGamma.L2R64RootFromFresh
import DGamma.L2R65YieldingOwner
import DGamma.L2R65OwnerArrival
import DGamma.L2R66OldRootControls
import DGamma.L2R66CheckedForeignRow
import DGamma.L2R66OldRootForeignRow

%default total
%unbound_implicits off

||| Use a certified negative lookup to observe the successful setFresh
||| value. Native birth is checked at the actual old-root Remove successor.
export
0 certifiedOwnerArrival : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (life : PublishedRootLife 5 False start) -> (controls : OldRootControls (pubEnd life)) ->
  (0 absent : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    @{fst fixtureDictionaries} 6 (registry (oldCleared controls)) = Nothing) ->
  OwnerArrival (pubEnd life) (pubCell life)
certifiedOwnerArrival life controls absent =
  case setFreshFromAbsent (fst fixtureDictionaries) 6 (freshFiber yieldingOwner Root) (registry (oldCleared controls)) absent of
    (applied ** decision) =>
      case rootFromFresh (fst fixtureDictionaries) (snd fixtureDictionaries) 6 yieldingOwner
        (oldCleared controls) valid (emptyGuard (bindings (registry (oldCleared controls)))) applied decision of
          (born ** found) => MkOwnerArrival (oldMarked controls) (oldCleared controls) (earlyApplicationFinal born)
            (markedEdge controls) (clearedEdge controls) (earlyApplicationChecked born) found
            (trans (checkedForeignRow (fst fixtureDictionaries) (snd fixtureDictionaries) 5 (OInsert 6 Root yieldingOwner) OInsertTag
              (oldCleared controls) (earlyApplicationFinal born) fiveSix (earlyApplicationChecked born))
              (trans (oldRootForeignRow controls 5 fiveFour) (pubFound life))) (pubActive life) (pubKey life)
  where
    0 fiveFour : Not (the Nat 5 = 4)
    fiveFour Refl impossible

    0 fiveSix : Not (the Nat 5 = 6)
    fiveSix Refl impossible

    0 valid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} (oldCleared controls) = True
    valid = checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 4)
      (oldMarked controls) (oldCleared controls) ORemoveTag (clearedEdge controls)

    0 emptyGuard : (entries : List (Binding Nat (FiberAt Nat Bool (\_ => Unit) Unit String))) ->
      provisionsDisjointFrom {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
        @{snd fixtureDictionaries} (componentProvisions yieldingOwner) entries = True
    emptyGuard [] = Refl
    emptyGuard (Bind _ _ :: rest) = emptyGuard rest
