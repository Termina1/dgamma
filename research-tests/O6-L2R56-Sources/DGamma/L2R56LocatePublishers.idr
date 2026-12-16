module DGamma.L2R56LocatePublishers

import Data.DPair
import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R33LeafBlocks
import DGamma.L2R35LeafSuffix
import DGamma.L2R39CellReadback
import DGamma.L2R39LeafBlock
import DGamma.L2R47Order
import DGamma.L2R47Route
import DGamma.L2R48BoundWindows
import DGamma.L2R53NativePublisher
import DGamma.L2R54PublicationTape
import DGamma.L2R56FiveRetention
import DGamma.L2R56PublisherSingleton
import DGamma.L2R56PublisherWindows

%default total
%unbound_implicits off

||| Given the two genuine lives, derive the nominal windows and order on
||| their literal append. The only history premises exclude earlier
||| lifecycle labels of the two actors from the actual base tape.
export
0 locateAdjacentPublishers :
  {0 initial, start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (past : Transitions initial start) ->
  (firstLife : PublishedRootLife 5 False start) ->
  (secondLife : PublishedRootLife 4 True (pubEnd firstLife)) ->
  (0 noFiveInBase : NoLifecycleBy 5 past) -> (0 noFourInBase : NoLifecycleBy 4 past) ->
  AdjacentPublisherWindows past firstLife secondLife
locateAdjacentPublishers past firstLife secondLife noFiveInBase noFourInBase =
  order (locatePenultimateWithCuts 5 past (publisherSingleton 5 firstLife) fourTrace noFiveInBase absentFive
    (snd (activeInstalledAtFromCell (fst fixtureDictionaries) 5
      (pubEnd firstLife) (pubCell firstLife) (pubFound firstLife) (pubActive firstLife)))
    (fst (activeInstalledAtFromCell (fst fixtureDictionaries) 5
      (pubEnd secondLife) (pubCell firstLife) (snd (rootFiveSurvivesFour firstLife secondLife)) (pubActive firstLife))))
    (locateTerminalWithCuts 4 throughFive (publisherSingleton 4 secondLife)
      (appendNoActorLife noFourInBase absentFour)
      (snd (activeInstalledAtFromCell (fst fixtureDictionaries) 4
        (pubEnd secondLife) (pubCell secondLife) (pubFound secondLife) (pubActive secondLife)))
      (fst (activeInstalledAtFromCell (fst fixtureDictionaries) 4
        (pubEnd secondLife) (pubCell secondLife) (pubFound secondLife) (pubActive secondLife))))
  where
    0 throughFive : Transitions initial (pubEnd firstLife)
    throughFive = appendTransitions past (rootFivePublicationTape firstLife)

    0 fourTrace : Transitions (pubEnd firstLife) (pubEnd secondLife)
    fourTrace = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherSingleton 4 secondLife)

    0 whole : Transitions initial (pubEnd secondLife)
    whole = appendTransitions throughFive fourTrace

    0 fiveNotFour : Not (the Nat 5 = 4)
    fiveNotFour Refl impossible

    0 fourNotFive : Not (the Nat 4 = 5)
    fourNotFive Refl impossible

    0 absentFive : NoLifecycleBy 5 fourTrace
    absentFive = noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries)
      5 (noActorInOnly fiveNotFour) (publisherSingleton 4 secondLife)

    0 absentFour : NoLifecycleBy 4 (rootFivePublicationTape firstLife)
    absentFour = noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries)
      4 (noActorInOnly fourNotFive) (publisherSingleton 5 firstLife)

    0 order : (firstWindow : WindowAtNativeCuts 5 whole past throughFive) ->
      (secondWindow : WindowAtNativeCuts 4 whole throughFive whole) ->
      AdjacentPublisherWindows past firstLife secondLife
    order firstWindow secondWindow = MkAdjacentPublisherWindows firstWindow secondWindow
      (orderByPhysicalGap (placedWindow firstWindow) (placedWindow secondWindow)
        throughFive throughFive (readsNativeThrough firstWindow) (readsNativeStart secondWindow)
        NoTransitions (sym (appendEmptyFuture throughFive)))
