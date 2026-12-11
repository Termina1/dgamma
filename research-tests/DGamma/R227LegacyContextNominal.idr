module DGamma.R227LegacyContextNominal

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19ActualCartesianSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19ReachedDecompositionSpike
import DGamma.CP5O19GridCertificationSpike
import DGamma.R227ContextSites
import DGamma.R227LegacyContextWindows
import DGamma.R222MacroAdjacentLayout
import DGamma.R224LegacyCoordinates
import DGamma.R225ActualLegacyLayout
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Every original prefix window remains before the first moved window by actual start/end laws.
export
0 contextFrontBeforeRight :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, sourceFinal : SystemState name key value world error} -> (source : Transitions initial sourceFinal) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (legacyBlocks : (actor : name) -> (member : Elem actor sourceOrder) ->
    LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member))) ->
  (actor : name) -> (member : Elem actor (actorPrefix swap)) ->
  BlockBefore name key world error value nameEq keyEq (cursorTrace (contextCursor nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)) actor (actorRight swap)
    (fst (contextFrontWindow nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks actor member)) (o19ActualRightLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)
contextFrontBeforeRight nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks actor member =
  o19BlockBeforeByCount (cursorTrace (contextCursor nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)) (fst (contextFrontWindow nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks actor member)) (o19ActualRightLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)
    (contextRewriteBounds (snd (snd (snd (contextFrontWindow nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks actor member)))) (fst (o19ActualMovedAbsoluteCounts nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks))
      (o19OrderedBoundaryLTE source (decomposedBlock blocks actor (contextSourceFrontMember swap member)) (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))
        (contextSourceFrontGap nameEq keyEq protocol swap source blocks premises safety actor member)))

||| Every original suffix window remains after the last moved window by actual end/start laws.
export
0 contextLeftBeforeTail :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, sourceFinal : SystemState name key value world error} -> (source : Transitions initial sourceFinal) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (legacyBlocks : (actor : name) -> (member : Elem actor sourceOrder) ->
    LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member))) ->
  (actor : name) -> (member : Elem actor (actorSuffix swap)) ->
  BlockBefore name key world error value nameEq keyEq (cursorTrace (contextCursor nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)) (actorLeft swap) actor
    (o19ActualLeftLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks) (fst (contextTailWindow nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks actor member))
contextLeftBeforeTail nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks actor member =
  o19BlockBeforeByCount (cursorTrace (contextCursor nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)) (o19ActualLeftLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks) (fst (contextTailWindow nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks actor member))
    (contextRewriteBounds (snd (snd (snd (o19ActualMovedAbsoluteCounts nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)))) (fst (snd (contextTailWindow nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks actor member)))
      (o19OrderedBoundaryLTE source (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) (decomposedBlock blocks actor (contextSourceTailMember swap member))
        (contextSourceTailGap nameEq keyEq protocol swap source blocks premises safety actor member)))

||| Eliminate the positional proof into actual BlockBefore on the same selected windows.
export
0 contextNativeSiteOrder :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, sourceFinal : SystemState name key value world error} -> (source : Transitions initial sourceFinal) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (legacyBlocks : (actor : name) -> (member : Elem actor sourceOrder) ->
    LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member))) ->
  (early, late : name) -> (first : O19SwapSite (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap) early) -> (last : O19SwapSite (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap) late) ->
  ContextForwardSites first last ->
  BlockBefore name key world error value nameEq keyEq (cursorTrace (contextCursor nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)) early late
    (contextWindowAt nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks first) (contextWindowAt nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks last)
contextNativeSiteOrder nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks early late (O19SiteBefore first) (O19SiteBefore last) (ContextFrontFront _ _ ordered) =
  contextFrontOrder nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks early late first last ordered
contextNativeSiteOrder nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks early _ (O19SiteBefore first) O19SiteRight _ =
  contextFrontBeforeRight nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks early first
contextNativeSiteOrder nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks early _ (O19SiteBefore first) O19SiteLeft _ =
  (contextJoinBlockOrder (cursorTrace (contextCursor nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks))
      (fst (contextFrontWindow nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks early first)) (o19ActualRightLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks) (o19ActualLeftLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks) (contextFrontBeforeRight nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks early first) (o19ActualMovedBlocksOrdered nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks))
contextNativeSiteOrder nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks early late (O19SiteBefore first) (O19SiteAfter last) _ =
  (contextJoinBlockOrder (cursorTrace (contextCursor nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks))
      (fst (contextFrontWindow nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks early first)) (o19ActualRightLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks) (fst (contextTailWindow nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks late last)) (contextFrontBeforeRight nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks early first) (contextJoinBlockOrder (cursorTrace (contextCursor nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks))
      (o19ActualRightLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks) (o19ActualLeftLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks) (fst (contextTailWindow nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks late last)) (o19ActualMovedBlocksOrdered nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks) (contextLeftBeforeTail nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks late last)))
contextNativeSiteOrder nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks _ _ O19SiteRight O19SiteLeft _ = o19ActualMovedBlocksOrdered nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks
contextNativeSiteOrder nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks _ late O19SiteRight (O19SiteAfter last) _ =
  (contextJoinBlockOrder (cursorTrace (contextCursor nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks))
      (o19ActualRightLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks) (o19ActualLeftLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks) (fst (contextTailWindow nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks late last)) (o19ActualMovedBlocksOrdered nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks) (contextLeftBeforeTail nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks late last))
contextNativeSiteOrder nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks _ late O19SiteLeft (O19SiteAfter last) _ = contextLeftBeforeTail nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks late last
contextNativeSiteOrder nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks early late (O19SiteAfter first) (O19SiteAfter last) (ContextTailTail _ _ ordered) =
  contextTailOrder nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks early late first last ordered

||| Construct the nominal selector, physical order/disjointness and coverage on the source-produced cursor.
public export
0 contextNominal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, sourceFinal : SystemState name key value world error} -> (source : Transitions initial sourceFinal) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (legacyBlocks : (actor : name) -> (member : Elem actor sourceOrder) ->
    LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member))) ->
  ActorBlockDecomposition name key world error value nameEq keyEq targetOrder (cursorTrace (contextCursor nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks))
contextNominal {name} {key} {world} {error} {value} {targetOrder} nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks =
  MkActorBlockDecomposition pick orderFor
    (\early, late, first, last, ordered =>
      o19OrderedBlockRangesDisjoint (cursorTrace (contextCursor nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks))
        (pick early first) (pick late last) (orderFor early late first last ordered))
    (o19ActualTargetLifecycleCoverage nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)
  where
    0 siteFor : (actor : name) -> Elem actor targetOrder -> O19SwapSite (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap) actor
    siteFor actor member = (contextSite (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap) (replace {p = Elem actor} (actorAfterExact swap) member))

    0 pick : (actor : name) -> Elem actor targetOrder -> LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor (cursorTrace (contextCursor nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks))
    pick actor member = contextWindowAt nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks (siteFor actor member)

    0 orderFor : (early, late : name) -> (first : Elem early targetOrder) -> (last : Elem late targetOrder) ->
      BeforeIn early late targetOrder ->
      BlockBefore name key world error value nameEq keyEq (cursorTrace (contextCursor nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)) early late
        (pick early first) (pick late last)
    orderFor early late first last ordered =
      contextNativeSiteOrder nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks
        early late (siteFor early first) (siteFor late last)
        (contextForwardSites (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap) (replace {p = UniqueKeys} (actorAfterExact swap) (o19ActualTargetUnique nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks))
          (siteFor early first) (siteFor late last)
          (replace {p = BeforeIn early late} (actorAfterExact swap) ordered))

||| The actual generic Cartesian layout is indexed by the new nominal selector at its canonical moved members.
export
0 contextNominalLayout :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, sourceFinal : SystemState name key value world error} -> (source : Transitions initial sourceFinal) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (legacyBlocks : (actor : name) -> (member : Elem actor sourceOrder) ->
    LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member))) ->
  MacroAdjacentLayout name key world error value nameEq keyEq
    (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))
    (decomposedBlock (contextNominal nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks) (actorRight swap) (replace {p = Elem (actorRight swap)} (sym (actorAfterExact swap)) (contextAfterPrefix (actorPrefix swap) {back = (actorRight swap) :: (actorLeft swap) :: (actorSuffix swap)} Here))) (decomposedBlock (contextNominal nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks) (actorLeft swap) (replace {p = Elem (actorLeft swap)} (sym (actorAfterExact swap)) (contextAfterPrefix (actorPrefix swap) {back = (actorRight swap) :: (actorLeft swap) :: (actorSuffix swap)} (There Here)))) (legacyChainCoordinates (cursorDerivation (contextCursor nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)))
contextNominalLayout {name} {key} {world} {error} {value} nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks =
  replace {p = \window => MacroAdjacentLayout name key world error value nameEq keyEq
      (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))
      window (decomposedBlock (contextNominal nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks) (actorLeft swap) (replace {p = Elem (actorLeft swap)} (sym (actorAfterExact swap)) (contextAfterPrefix (actorPrefix swap) {back = (actorRight swap) :: (actorLeft swap) :: (actorSuffix swap)} (There Here)))) (legacyChainCoordinates (cursorDerivation (contextCursor nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)))} (sym rightSelected)
    (replace {p = \window => MacroAdjacentLayout name key world error value nameEq keyEq
        (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))
        (o19ActualRightLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks) window (legacyChainCoordinates (cursorDerivation (contextCursor nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)))} (sym leftSelected)
      (legacyActualCursorLayout nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks))
  where
    0 rightSelected : (decomposedBlock (contextNominal nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks) (actorRight swap) (replace {p = Elem (actorRight swap)} (sym (actorAfterExact swap)) (contextAfterPrefix (actorPrefix swap) {back = (actorRight swap) :: (actorLeft swap) :: (actorSuffix swap)} Here))) = (o19ActualRightLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)
    rightSelected =
      cong (\site => contextWindowAt nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks site)
        (trans (cong (contextSite (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap)) (contextRestoreElem (actorAfterExact swap) (contextAfterPrefix (actorPrefix swap) {back = (actorRight swap) :: (actorLeft swap) :: (actorSuffix swap)} Here)))
          (contextClassifiesRight (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap)))

    0 leftSelected : (decomposedBlock (contextNominal nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks) (actorLeft swap) (replace {p = Elem (actorLeft swap)} (sym (actorAfterExact swap)) (contextAfterPrefix (actorPrefix swap) {back = (actorRight swap) :: (actorLeft swap) :: (actorSuffix swap)} (There Here)))) = (o19ActualLeftLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)
    leftSelected =
      cong (\site => contextWindowAt nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks site)
        (trans (cong (contextSite (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap)) (contextRestoreElem (actorAfterExact swap) (contextAfterPrefix (actorPrefix swap) {back = (actorRight swap) :: (actorLeft swap) :: (actorSuffix swap)} (There Here))))
          (contextClassifiesLeft (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap)))
