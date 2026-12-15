module DGamma.L2R66ClearOldRoot

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP4DeletionChildlessInvariant
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R53Publisher
import DGamma.L2R53NativePublisher
import DGamma.L2R54RootFourFrame
import DGamma.L2R65PublicationForeignRow
import DGamma.L2R65PublicationChildless
import DGamma.L2R65TwoRootRouteChildless
import DGamma.L2R65RetirePresent
import DGamma.L2R65RemoveReady
import DGamma.L2R66DeclarationRoster
import DGamma.L2R66RosterErase
import DGamma.L2R66RosterDeleteRead
import DGamma.L2R66RosterReplaceRead
import DGamma.L2R66OldRootControls

%default total
%unbound_implicits off

||| Run the two native leaf controls on the route's actual publisher
||| successor. The projected edit is justified by those specific controls.
export
0 clearOldRoot : {source : Registry Nat Bool (\_ => Unit) Unit String} -> {word : List Nat} ->
  {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (route : ReleaseRoute (fst fixtureDictionaries) (snd fixtureDictionaries) () source word
    [(4, publishingRoot True), (5, publishingRoot False)] start) ->
  (life : PublishedRootLife 5 False start) ->
  (0 sourceValid : registryWellFormed {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    @{fst fixtureDictionaries} @{snd fixtureDictionaries} (MkSystemState () source) = True) -> OldRootControls (pubEnd life)
clearOldRoot {source} lifeRoute life sourceValid = work (pubEnd life)
  (trans (publicationForeignRow life 4 distinct) (rootFourAtOrderedEnd lifeRoute))
  (publicationChildless life 4 (twoRootRouteChildless (fst fixtureDictionaries) (snd fixtureDictionaries)
    4 5 (publishingRoot True) (publishingRoot False) () source lifeRoute sourceValid))
  (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 5)
    (pubOpened life) (pubEnd life) LFinishTag (pubFinished life))
  where
    Cells : Type
    Cells = Registry Nat Bool (\_ => Unit) Unit String

    old : Fiber Nat Bool (\_ => Unit) Unit String
    old = freshFiber (publishingRoot True) Root

    0 distinct : Not (the Nat 4 = 5)
    distinct Refl impossible

    0 work : (cut : SystemState Nat Bool (\_ => Unit) Unit String) ->
      (0 found : lookupFiber @{fst fixtureDictionaries} 4 (registry cut) = Just old) ->
      (0 leaf : hasChild {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
        @{fst fixtureDictionaries} 4 (registry cut) = False) ->
      (0 valid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} cut = True) -> OldRootControls cut
    work (MkSystemState () (MkCoeffectContext entries indices)) found leaf valid =
      case retirePresent (fst fixtureDictionaries) (snd fixtureDictionaries) 4 () (MkCoeffectContext entries indices) old found valid of
        (checked, markedFound) => MkOldRootControls marked cleared checked
          (removeReady (fst fixtureDictionaries) (snd fixtureDictionaries) 4 () markedCells markedRow markedFound Refl Refl
            (hasChildReplaceFalse (fst fixtureDictionaries) 4 4 markedRow old (MkCoeffectContext entries indices) found Refl leaf)
            (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 4)
              (MkSystemState () (MkCoeffectContext entries indices)) marked ORetireTag checked))
          (trans (rosterDeleteRead (fst fixtureDictionaries) 4 (bindings markedCells))
            (cong (rosterErase (fst fixtureDictionaries) 4)
              (rosterReplaceRead (fst fixtureDictionaries) 4 old markedRow entries found Refl)))
      where
        markedRow : Fiber Nat Bool (\_ => Unit) Unit String
        markedRow = retireFiber old

        markedCells : Cells
        markedCells = replaceBinding @{fst fixtureDictionaries} 4 markedRow (MkCoeffectContext entries indices)

        marked : SystemState Nat Bool (\_ => Unit) Unit String
        marked = MkSystemState () markedCells

        cleared : SystemState Nat Bool (\_ => Unit) Unit String
        cleared = MkSystemState () (deleteBinding @{fst fixtureDictionaries} 4 markedCells)
