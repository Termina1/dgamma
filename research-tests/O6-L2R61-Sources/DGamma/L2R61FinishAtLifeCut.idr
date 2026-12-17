module DGamma.L2R61FinishAtLifeCut

import Data.DPair
import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R18ReleaseInterval
import DGamma.L2R60PhysicalLifeCut

%default total
%unbound_implicits off

||| Expose the checked Finish as a production occurrence, exactly one
||| physical edge after the corresponding Begin cut.
export
0 finishAtLifeCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  (cut : PhysicalLifeCut ne ke actor tape) ->
  (hit : LocatedActionOccurrence (LAdvance actor) tape **
    locatedActionOrdinal hit = S (transitionCount (lifeBefore cut)))
finishAtLifeCut {ne} {ke} {actor} cut =
  (MkLocatedActionOccurrence (lifeOpen cut) (lifeThrough cut)
    (appendTransitions (lifeBefore cut) (MoreTransitions begin NoTransitions)) finish (lifeAfter cut) Refl
    (trans (appendTransitionsAssociative (lifeBefore cut) (MoreTransitions begin NoTransitions)
      (MoreTransitions finish (lifeAfter cut))) (sym (lifeWholeSplit cut))) **
    trans (releaseAppendCount (lifeBefore cut) (MoreTransitions begin NoTransitions))
      (trans (sym (plusSuccRightSucc (transitionCount (lifeBefore cut)) 0))
        (cong S (plusZeroRightNeutral (transitionCount (lifeBefore cut))))))
  where
    0 begin : Transition (lifeStart cut) (lifeOpen cut)
    begin = Fired ne ke (LBegin actor) LBeginTag (lifeBeginCheck cut)

    0 finish : Transition (lifeOpen cut) (lifeThrough cut)
    finish = Fired ne ke (LAdvance actor) LFinishTag (lifeFinishCheck cut)
