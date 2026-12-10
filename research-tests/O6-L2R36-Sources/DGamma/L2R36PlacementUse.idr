module DGamma.L2R36PlacementUse

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R36SiblingCells
import DGamma.L2R36PlacedPair
import DGamma.L2R36ChildSites
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Exercise the placed child's quantified timing field on both actual
||| checked edges, with one and the same fresh physical birth witness.
export
0 placedChildAtBothSites : {0 aEnd, bCut, bEnd : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aEnd} ->
  (past : Transitions (siblingState 0) bCut) ->
  (life : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] bCut bEnd) ->
  (0 placed : PlacedSiblingPair original (appendTransitions past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life))) ->
  (isSupported @{fst fixtureDictionaries} @{snd fixtureDictionaries} 3 aEnd = True,
   isSupported @{fst fixtureDictionaries} @{snd fixtureDictionaries} 3 bEnd = True,
   (component : Component Bool (\key => Unit) Unit String **
    birth : LocatedGeneratedRegistration 3 0 component
      (appendTransitions past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life)) **
    (LT (registrationOrdinal birth) (locatedActionOrdinal
      (singletonLeafOpeningSite (fst fixtureDictionaries) (snd fixtureDictionaries) 3 past life)),
     LT (registrationOrdinal birth) (locatedActionOrdinal
      (singletonLeafFinishSite (fst fixtureDictionaries) (snd fixtureDictionaries) 3 past life)))))
placedChildAtBothSites past life placed = case childGenerationBeforeOwnLifecycle (placedProductionInput placed)
  3 0 (There Here) (setFiberLifecycle (freshFiber (siblingProgram []) (ChildOf 0)) (Active id EmptyView))
  (finishedChildCell (originalFinishedRegistry placed)) Refl of
    (component ** birth ** (fresh, earlier)) =>
      (orderSound (originalFinishedOrder placed) 3 (There Here),
       orderSound (actualFinishedOrder placed) 3 (There Here),
       (component ** birth **
        (earlier (LBegin 3) (singletonLeafOpeningSite (fst fixtureDictionaries) (snd fixtureDictionaries) 3 past life) Refl Refl,
         earlier (LAdvance 3) (singletonLeafFinishSite (fst fixtureDictionaries) (snd fixtureDictionaries) 3 past life) Refl Refl)))

||| Placement does not supply the next canonical-block premise. The
||| reached BA Root4 is supported in the order but still inactive. Thus
||| the exact placed trace cannot supply the required block family for
||| this order; no claim is made about a further checked extension.
export
0 placedPairMissingRootBlock : {0 aEnd, bEnd : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aEnd} -> {0 reached : Transitions (siblingState 0) bEnd} ->
  (0 placed : PlacedSiblingPair original reached) ->
  Not ((n : Nat) -> Elem n [0,3,4,5] -> LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) n reached)
placedPairMissingRootBlock {bEnd} placed blocks = absurd
  (trans (sym inactive) (blockActiveAtFinal (blocks 4 (There (There Here)))))
  where
    0 apart : Not (the Nat 4 = 3)
    apart Refl impossible
    0 read : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
      @{fst fixtureDictionaries} 4 (registry bEnd) = Just (freshFiber (anchorComponent True) Root)
    read = otherFinishedCell (actualFinishedRegistry placed) 4 apart
    0 inactive : supportedActiveAt @{fst fixtureDictionaries} 4 bEnd = False
    inactive = rewrite read in Refl
