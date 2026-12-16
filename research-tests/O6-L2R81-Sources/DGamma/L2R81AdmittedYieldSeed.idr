module DGamma.L2R81AdmittedYieldSeed

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R23GroupRanks
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R73AcceptAnchorSeed
import DGamma.L2R73AcceptedAnchorSeed
import DGamma.L2R74NativeJoinMember
import DGamma.L2R74NewCatalogSplit
import DGamma.L2R75TapePhaseEvidence
import DGamma.L2R75AnchoredPacketMacro

%default total
%unbound_implicits off

||| Read the seed actually chosen under the admitted restored scanner at
||| the real early birth. The moved root need not itself be that seed.
export
0 admittedYieldSeed :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (0 admitted : AnchoredPacketMacro actual) ->
  AcceptedAnchorSeed (fst fixtureDictionaries) (snd fixtureDictionaries)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
    (MkRootCatalogEntry (transitionCount (passagePrefix (reachedPassage actual)))
      (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)))
admittedYieldSeed {actual} admitted = case nativeJoinMember
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
    (scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual)))
    (scanRootCatalog (S (transitionCount (passagePrefix (reachedPassage actual)) + 5)) (passageNewSuffixTrail (reachedPassage actual)))
    (MkRootCatalogEntry (transitionCount (passagePrefix (reachedPassage actual)))
      (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)))
    (newCatalogSplit (oldFamily actual) (newFamily actual) (reachedPassage actual)) of
  (member ** _) => acceptAnchorSeed (fst fixtureDictionaries) (snd fixtureDictionaries)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
    (MkRootCatalogEntry (transitionCount (passagePrefix (reachedPassage actual)))
      (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)))
    member (wholePhaseCheck (macroRestoredPhases admitted)) (macroAnchor admitted) (macroAnchorExact admitted)
