module DGamma.R278OwnedSiteBoundary

import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ActualCartesianSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.R278OriginalSiteMember
import DGamma.R278TargetSiteStart

%default total
%unbound_implicits off

||| Source order and the actual zero gap bound the constructor-owned target
||| coordinates. The two exterior regions use their original memberships;
||| reversed/equal site classes are excluded by actual order uniqueness.
public export
0 r278OwnedSiteBoundary :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  {early, late : name} ->
  (earlySite : O19SwapSite (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap) early) ->
  (lateSite : O19SwapSite (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap) late) ->
  BeforeIn early late targetOrder ->
  LTE (r278TargetSiteStart swap blocks (safetyLeftInOrder safety) (safetyRightInOrder safety) earlySite +
    actorBlockTransitionCount (decomposedBlock blocks early (r278OriginalSiteMember swap (safetyLeftInOrder safety) (safetyRightInOrder safety) earlySite)))
    (r278TargetSiteStart swap blocks (safetyLeftInOrder safety) (safetyRightInOrder safety) lateSite)
r278OwnedSiteBoundary nameEq keyEq protocol swap source blocks bundle safety earlySite lateSite ordered =
  solve earlySite lateSite (replace {p = BeforeIn early late} (actorAfterExact swap) ordered)
  where
    0 Site : name -> Type
    Site = O19SwapSite (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap)
    0 sourceMember : {owner : name} -> Site owner -> Elem owner sourceOrder
    sourceMember = r278OriginalSiteMember swap (safetyLeftInOrder safety) (safetyRightInOrder safety)
    0 original : {owner : name} -> Site owner -> LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source
    original {owner} site = decomposedBlock blocks owner (sourceMember site)
    0 targetStart : {owner : name} -> Site owner -> Nat
    targetStart = r278TargetSiteStart swap blocks (safetyLeftInOrder safety) (safetyRightInOrder safety)
    0 newOrder : List name
    newOrder = actorPrefix swap ++ (actorRight swap :: actorLeft swap :: actorSuffix swap)
    0 newUnique : UniqueKeys newOrder
    newUnique = o19SwapLeadingUnique (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap)
      (replace {p = UniqueKeys} (actorBeforeExact swap) (o19DecomposedOrderUnique sourceOrder blocks))
    0 sourceBound : {x, y : name} -> (a : Site x) -> (b : Site y) ->
      BeforeIn x y (actorPrefix swap ++ (actorLeft swap :: actorRight swap :: actorSuffix swap)) ->
      LTE (transitionCount (traceBeforeBlock (original a)) + actorBlockTransitionCount (original a)) (transitionCount (traceBeforeBlock (original b)))
    sourceBound {x} {y} a b order =
      replace {p = \end => LTE end (transitionCount (traceBeforeBlock (original b)))} (o19PrefixThroughCount (original a))
        (o19OrderedBoundaryLTE source (original a) (original b)
          (decomposedBlocksFollowOrder blocks x y (sourceMember a) (sourceMember b)
            (replace {p = BeforeIn x y} (sym (actorBeforeExact swap)) order)))
    0 endLeft : (targetStart O19SiteLeft + actorBlockTransitionCount (original O19SiteLeft)) =
      transitionCount (traceBeforeBlock (original O19SiteRight)) + actorBlockTransitionCount (original O19SiteRight)
    endLeft = trans (sym (plusAssociative (targetStart O19SiteRight) (actorBlockTransitionCount (original O19SiteRight))
      (actorBlockTransitionCount (original O19SiteLeft))))
      (trans (cong (targetStart O19SiteRight +) (plusCommutative (actorBlockTransitionCount (original O19SiteRight))
        (actorBlockTransitionCount (original O19SiteLeft))))
        (trans (plusAssociative (targetStart O19SiteRight) (actorBlockTransitionCount (original O19SiteLeft)) (actorBlockTransitionCount (original O19SiteRight)))
          (cong (+ actorBlockTransitionCount (original O19SiteRight))
            (sym (o19AdjacentBlockStartCount (original O19SiteLeft) (original O19SiteRight) (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety))))))
    0 solve : {x, y : name} -> (a : Site x) -> (b : Site y) -> BeforeIn x y newOrder ->
      LTE (targetStart a + actorBlockTransitionCount (original a)) (targetStart b)
    solve (O19SiteBefore p) (O19SiteBefore q) order = sourceBound (O19SiteBefore p) (O19SiteBefore q)
      (o19BeforeChangeSuffix (actorPrefix swap) (actorRight swap :: actorLeft swap :: actorSuffix swap)
        (actorLeft swap :: actorRight swap :: actorSuffix swap) newUnique q order)
    solve (O19SiteBefore p) O19SiteRight order = sourceBound (O19SiteBefore p) O19SiteLeft
      (o19BeforeAppendedSelected (actorPrefix swap) (actorLeft swap) (actorRight swap :: actorSuffix swap) p)
    solve (O19SiteBefore p) O19SiteLeft order = transitive
      (sourceBound (O19SiteBefore p) O19SiteLeft (o19BeforeAppendedSelected (actorPrefix swap) (actorLeft swap) (actorRight swap :: actorSuffix swap) p))
      (lteAddRight (targetStart O19SiteRight))
    solve (O19SiteBefore p) (O19SiteAfter q) order = sourceBound (O19SiteBefore p) (O19SiteAfter q)
      (o19BeforeAcrossAppend (actorPrefix swap) (actorLeft swap :: actorRight swap :: actorSuffix swap) p (There (There q)))
    solve O19SiteRight (O19SiteBefore q) order = void (o19BeforeAsymmetric newUnique order
      (o19BeforeAppendedSelected (actorPrefix swap) (actorRight swap) (actorLeft swap :: actorSuffix swap) q))
    solve O19SiteRight O19SiteRight order = void (o19BeforeAsymmetric newUnique order order)
    solve O19SiteRight O19SiteLeft order = reflexive
    solve O19SiteRight (O19SiteAfter q) order = transitive (lteAddRight (targetStart O19SiteLeft))
      (replace {p = \end => LTE end (targetStart (O19SiteAfter q))} (sym endLeft)
        (sourceBound O19SiteRight (O19SiteAfter q) (o19BeforeInPrepend (actorPrefix swap) (BeforeThere {other = actorLeft swap} (BeforeHere q)))))
    solve O19SiteLeft (O19SiteBefore q) order = void (o19BeforeAsymmetric newUnique order
      (o19BeforeAcrossAppend (actorPrefix swap) (actorRight swap :: actorLeft swap :: actorSuffix swap) q (There Here)))
    solve O19SiteLeft O19SiteRight order = void (o19BeforeAsymmetric newUnique order
      (o19BeforeInPrepend (actorPrefix swap) (BeforeHere Here)))
    solve O19SiteLeft O19SiteLeft order = void (o19BeforeAsymmetric newUnique order order)
    solve O19SiteLeft (O19SiteAfter q) order = replace {p = \end => LTE end (targetStart (O19SiteAfter q))} (sym endLeft)
      (sourceBound O19SiteRight (O19SiteAfter q) (o19BeforeInPrepend (actorPrefix swap) (BeforeThere {other = actorLeft swap} (BeforeHere q))))
    solve (O19SiteAfter p) (O19SiteBefore q) order = void (o19BeforeAsymmetric newUnique order
      (o19BeforeAcrossAppend (actorPrefix swap) (actorRight swap :: actorLeft swap :: actorSuffix swap) q (There (There p))))
    solve (O19SiteAfter p) O19SiteRight order = void (o19BeforeAsymmetric newUnique order
      (o19BeforeInPrepend (actorPrefix swap) (BeforeHere (There p))))
    solve (O19SiteAfter p) O19SiteLeft order = void (o19BeforeAsymmetric newUnique order
      (o19BeforeInPrepend (actorPrefix swap) (BeforeThere {other = actorRight swap} (BeforeHere p))))
    solve {x} {y} (O19SiteAfter p) (O19SiteAfter q) order = sourceBound (O19SiteAfter p) (O19SiteAfter q)
      (replace {p = BeforeIn x y} (sym (appendAssociative (actorPrefix swap) [actorLeft swap, actorRight swap] (actorSuffix swap)))
        (o19BeforeChangePrefix (actorPrefix swap ++ [actorRight swap, actorLeft swap])
          (actorPrefix swap ++ [actorLeft swap, actorRight swap]) (actorSuffix swap)
          (replace {p = UniqueKeys} (appendAssociative (actorPrefix swap) [actorRight swap, actorLeft swap] (actorSuffix swap)) newUnique)
          p (replace {p = BeforeIn x y} (appendAssociative (actorPrefix swap) [actorRight swap, actorLeft swap] (actorSuffix swap)) order)))
