module DGamma.L2R61BeginAtLifeCut

import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R60PhysicalLifeCut

%default total
%unbound_implicits off

||| Expose the checked Begin as a production occurrence at its reached cut.
||| The prefix is not an entry anchor; it includes every preceding edge.
export
0 beginAtLifeCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  (cut : PhysicalLifeCut ne ke actor tape) ->
  (hit : LocatedActionOccurrence (LBegin actor) tape **
    locatedActionOrdinal hit = transitionCount (lifeBefore cut))
beginAtLifeCut {ne} {ke} {actor} cut =
  (MkLocatedActionOccurrence (lifeStart cut) (lifeOpen cut) (lifeBefore cut)
    (Fired ne ke (LBegin actor) LBeginTag (lifeBeginCheck cut))
    (MoreTransitions (Fired ne ke (LAdvance actor) LFinishTag (lifeFinishCheck cut)) (lifeAfter cut))
    Refl (sym (lifeWholeSplit cut)) ** Refl)
