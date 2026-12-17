module DGamma.R287MovedLeftCut

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R264DropTape
import DGamma.R264DropAtJoin
import DGamma.R281ReachedOASuccess
import DGamma.R282HopHistory
import DGamma.R284CertifiedOA
import DGamma.R284MovedLeftSite
import DGamma.R287DropPastHead

%default total
%unbound_implicits off

||| Read the measured moved left's pre-state by dropping exactly its
||| reached ordinal on the real cursor. The sealed decomposition fixes
||| that physical cut at the diamond's swapped middle.
public export
0 r287MovedLeftCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {leftRequest, rightRequest : Action name key value world error} ->
  {left : LocatedActionOccurrence leftRequest (cursorTrace prior)} ->
  {right : LocatedActionOccurrence rightRequest (cursorTrace prior)} ->
  (seal : R284CertifiedOA prior left right rightOwner) -> (site : R284MovedLeftSite seal) ->
  actionBeforeState (R284MovedLeftSite.movedLeft site) = swappedMiddle (reachedDiamond (DPair.fst seal))
r287MovedLeftCut {name} {key} {world} {error} {value} {first} {left} seal site =
  trans (sym (cong DPair.fst (r264DropAtJoin (beforeActionOccurrence hit)
    (MoreTransitions (locatedTransition hit) (afterActionOccurrence hit)))))
    (trans (cong (\tape => DPair.fst (r264DropTape (locatedActionOrdinal hit) tape)) (actionOccurrenceDecomposition hit))
      (trans (cong (\ordinal => DPair.fst (r264DropTape ordinal (cursorTrace (nextCursor step)))) (movedLeftAt site))
        (trans (cong readCut (nextNodeExact step))
          (trans (cong (\tape => DPair.fst (r264DropTape (S (locatedActionOrdinal left)) tape)) (swappedDecomposition (reachedNode step)))
            (cong DPair.fst (r287DropPastHead (beforeActionOccurrence left) (movedRight (reachedDiamond step))
              (MoreTransitions (LocalRelationalDiamond.movedLeft (reachedDiamond step)) (replayedSuffix (reachedNode step)))))))))
  where
    0 step : R281ReachedOASuccess prior left right rightOwner
    step = DPair.fst seal

    0 hit : LocatedActionOccurrence leftRequest (cursorTrace (nextCursor step))
    hit = R284MovedLeftSite.movedLeft site

    0 readCut : (end : SystemState name key value world error ** Transitions first end) -> SystemState name key value world error
    readCut (_ ** tape) = DPair.fst (r264DropTape (S (locatedActionOrdinal left)) tape)
