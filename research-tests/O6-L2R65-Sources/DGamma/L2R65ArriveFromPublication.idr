module DGamma.L2R65ArriveFromPublication

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP4DeletionChildlessInvariant
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R53Publisher
import DGamma.L2R53NativePublisher
import DGamma.L2R54RootFourFrame
import DGamma.L2R64FalseObserver
import DGamma.L2R64RootFromFresh
import DGamma.L2R65YieldingOwner
import DGamma.L2R65OwnerArrival
import DGamma.L2R65PublicationForeignRow
import DGamma.L2R65PublicationChildless
import DGamma.L2R65TwoRootRouteChildless
import DGamma.L2R65RetirePresent
import DGamma.L2R65RemoveReady

%default total
%unbound_implicits off

||| Try the fresh owner6 registration at the actual publication cut,
||| after the checked old Root4 controls. Neither an expected registry
||| nor an oracle asserting the new name is free is used.
export
0 arriveFromPublication : {source : Registry Nat Bool (\_ => Unit) Unit String} -> {word : List Nat} ->
  {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (route : ReleaseRoute (fst fixtureDictionaries) (snd fixtureDictionaries) () source word
    [(4, publishingRoot True), (5, publishingRoot False)] start) ->
  (life : PublishedRootLife 5 False start) ->
  (0 sourceValid : registryWellFormed {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String} @{fst fixtureDictionaries} @{snd fixtureDictionaries} (MkSystemState () source) = True) ->
  Maybe (OwnerArrival (pubEnd life) (pubCell life))
arriveFromPublication {source} {start} route life sourceValid = work (pubEnd life)
  (trans (publicationForeignRow life 4 fourApart) (rootFourAtOrderedEnd route))
  (publicationChildless life 4 (twoRootRouteChildless (fst fixtureDictionaries) (snd fixtureDictionaries)
    4 5 (publishingRoot True) (publishingRoot False) () source route sourceValid))
  (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 5)
    (pubOpened life) (pubEnd life) LFinishTag (pubFinished life)) (pubFound life)
  where
    Cells : Type
    Cells = Registry Nat Bool (\_ => Unit) Unit String

    0 fourApart : Not (the Nat 4 = 5)
    fourApart Refl impossible

    0 fiveFour : Not (the Nat 5 = 4)
    fiveFour Refl impossible

    0 fiveSix : Not (the Nat 5 = 6)
    fiveSix Refl impossible

    0 keyless : (entries : List (Binding Nat (FiberAt Nat Bool (\_ => Unit) Unit String))) ->
      provisionsDisjointFrom {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
        @{snd fixtureDictionaries} (componentProvisions yieldingOwner) entries = True
    keyless [] = Refl
    keyless (Bind _ _ :: rest) = keyless rest

    0 work : (cut : SystemState Nat Bool (\_ => Unit) Unit String) ->
      (0 found : lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
        @{fst fixtureDictionaries} 4 (registry cut) = Just (freshFiber (publishingRoot True) Root)) ->
      (0 leaf : hasChild {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
        @{fst fixtureDictionaries} 4 (registry cut) = False) ->
      (0 valid : registryWellFormed {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String} @{fst fixtureDictionaries} @{snd fixtureDictionaries} cut = True) ->
      (0 provider : lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
        @{fst fixtureDictionaries} 5 (registry cut) = Just (pubCell life)) -> Maybe (OwnerArrival cut (pubCell life))
    work (MkSystemState () cells) found leaf valid provider =
      case retirePresent (fst fixtureDictionaries) (snd fixtureDictionaries) 4 () cells old found valid of
        (retiredChecked, retiredFound) =>
          grow retiredChecked (removeReady (fst fixtureDictionaries) (snd fixtureDictionaries) 4 () markedCells marked
            retiredFound Refl Refl (hasChildReplaceFalse (fst fixtureDictionaries) 4 4 marked old cells found Refl leaf)
            (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 4)
              (MkSystemState () cells) (MkSystemState () markedCells) ORetireTag retiredChecked))
      where
        old : Fiber Nat Bool (\_ => Unit) Unit String
        old = freshFiber (publishingRoot True) Root

        marked : Fiber Nat Bool (\_ => Unit) Unit String
        marked = retireFiber old

        markedCells : Cells
        markedCells = replaceBinding @{fst fixtureDictionaries} 4 marked cells

        cleared : Cells
        cleared = deleteBinding @{fst fixtureDictionaries} 4 markedCells

        0 grow : (0 retiredChecked : checkedApplyAction {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String} @{fst fixtureDictionaries} @{snd fixtureDictionaries}
          (ORetire 4) (MkSystemState () cells) = Just (ORetireTag, MkSystemState () markedCells)) ->
          (0 removedChecked : checkedApplyAction {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String} @{fst fixtureDictionaries} @{snd fixtureDictionaries}
          (ORemove 4) (MkSystemState () markedCells) = Just (ORemoveTag, MkSystemState () cleared)) ->
          Maybe (OwnerArrival (MkSystemState () cells) (pubCell life))
        grow retiredChecked removedChecked = observe (setFresh @{fst fixtureDictionaries} 6 (freshFiber yieldingOwner Root) cleared) Refl
          where
            0 observe : (seen : Maybe (CoeffectApplied {key = Nat} {value = FiberAt Nat Bool (\_ => Unit) Unit String} cleared)) ->
              (0 read : setFresh @{fst fixtureDictionaries} 6 (freshFiber yieldingOwner Root) cleared = seen) ->
              Maybe (OwnerArrival (MkSystemState () cells) (pubCell life))
            observe Nothing read = Nothing
            observe (Just applied) read = case rootFromFresh (fst fixtureDictionaries) (snd fixtureDictionaries) 6 yieldingOwner
              (MkSystemState () cleared) (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries)
                (ORemove 4) (MkSystemState () markedCells) (MkSystemState () cleared) ORemoveTag removedChecked)
              (keyless (bindings cleared)) applied read of
                (born ** ownerFound) => Just (MkOwnerArrival (MkSystemState () markedCells) (MkSystemState () cleared)
                  (earlyApplicationFinal born) retiredChecked removedChecked (earlyApplicationChecked born) ownerFound
                  (trans (systemLocalUpdateForeign (fst fixtureDictionaries) 5 6 fiveSix (MkSystemState () cleared) (earlyApplicationFinal born)
                    (applyActionLocalUpdate (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 6 Root yieldingOwner)
                      (MkSystemState () cleared) (earlyApplicationFinal born) OInsertTag
                      (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 6 Root yieldingOwner)
                        (MkSystemState () cleared) (earlyApplicationFinal born) OInsertTag (earlyApplicationChecked born))))
                    (trans (lookupDeleteOther @{fst fixtureDictionaries} 5 4 fiveFour markedCells)
                      (trans (lookupReplaceOther @{fst fixtureDictionaries} 5 4 fiveFour marked cells) provider)))
                  (pubActive life) (pubKey life))
