module DGamma.L2R35NativeRootWord

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R23ChainWord
import DGamma.L2R26WordBirth
import DGamma.L2R32LocatedWord
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RouteWords
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the checked BA route word. The root positions are observations
||| of actual edges at physical ordinals, not an equality of histories.
export
0 siblingBAReadsWord : {final : SystemState Nat Bool (\key => Unit) Unit String} ->
  (run : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
    [2,1] [(4, anchorComponent True), (5, anchorComponent False)] final) ->
  chainWord (appendTransitions siblingPrefix (releaseRouteTrace run)) =
    chainWord siblingPrefix ++ [ORemove 2, ORemove 1, OInsert 4 Root (anchorComponent True), OInsert 5 Root (anchorComponent False)]
siblingBAReadsWord run = trans (chainWordAppend siblingPrefix (releaseRouteTrace run))
  (cong (chainWord siblingPrefix ++) (trans
    (sym (trailChainWord (nativeTrailOfChain (releaseRouteTrace run)))) (releaseRouteWord run)))

||| All root birth sites in the reached native word, including its origin.
export
0 siblingBARootSites : (slot, root : Nat) -> (comp : Component Bool (\key => Unit) Unit String) ->
  (0 actual : wordSlot slot (chainWord siblingPrefix ++
    [ORemove 2, ORemove 1, OInsert 4 Root (anchorComponent True), OInsert 5 Root (anchorComponent False)]) =
      Just (OInsert root Root comp)) ->
  Either (slot = 0, root = 0) (Either (slot = 12, root = 4) (slot = 13, root = 5))
siblingBARootSites Z root comp actual = case actual of Refl => Left (Refl, Refl)
siblingBARootSites (S Z) root comp actual = case actual of Refl impossible
siblingBARootSites (S (S Z)) root comp actual = case actual of Refl impossible
siblingBARootSites (S (S (S Z))) root comp actual = case actual of Refl impossible
siblingBARootSites (S (S (S (S Z)))) root comp actual = case actual of Refl impossible
siblingBARootSites (S (S (S (S (S Z))))) root comp actual = case actual of Refl impossible
siblingBARootSites (S (S (S (S (S (S Z)))))) root comp actual = case actual of Refl impossible
siblingBARootSites (S (S (S (S (S (S (S Z))))))) root comp actual = case actual of Refl impossible
siblingBARootSites (S (S (S (S (S (S (S (S Z)))))))) root comp actual = case actual of Refl impossible
siblingBARootSites (S (S (S (S (S (S (S (S (S Z))))))))) root comp actual = case actual of Refl impossible
siblingBARootSites (S (S (S (S (S (S (S (S (S (S Z)))))))))) root comp actual = case actual of Refl impossible
siblingBARootSites (S (S (S (S (S (S (S (S (S (S (S Z))))))))))) root comp actual = case actual of Refl impossible
siblingBARootSites (S (S (S (S (S (S (S (S (S (S (S (S Z)))))))))))) root comp actual = case actual of Refl => Right (Left (Refl, Refl))
siblingBARootSites (S (S (S (S (S (S (S (S (S (S (S (S (S Z))))))))))))) root comp actual = case actual of Refl => Right (Right (Refl, Refl))
siblingBARootSites (S (S (S (S (S (S (S (S (S (S (S (S (S (S later)))))))))))))) root comp actual = case actual of Refl impossible
