module DGamma.L2R35NeutralHistories

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R33RegistrationPrefix
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R34Release
import DGamma.L2R35LeafSuffix
import DGamma.L2R35ObservedOpening
import DGamma.L2R35OriginalNeutralPair
import DGamma.L2R35WholeDiscipline
import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Frozen registration discipline on both actual lifecycle continuations
||| and the full physical prefix mapping. Endpoint absence of siblings 1/2
||| is not historical withdrawal; all three real births are paired.
export
0 neutralHistories : {0 oldCut, oldFinal, cut, final : SystemState Nat Bool (\key => Unit) Unit String} ->
  (oldRoute : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
    [1,2] [(4, anchorComponent True), (5, anchorComponent False)] oldCut) ->
  (oldLife : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] oldCut oldFinal) ->
  (route : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
    [2,1] [(4, anchorComponent True), (5, anchorComponent False)] cut) ->
  (life : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] cut final) ->
  (RegistrationDiscipline (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries)
    (appendTransitions siblingPrefix (appendTransitions (releaseRouteTrace oldRoute)
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) oldLife))),
   RegistrationDiscipline (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries)
    (appendTransitions siblingPrefix (appendTransitions (releaseRouteTrace route)
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life))),
   CanonicalRegistrationCorrespondence
     (appendTransitions siblingPrefix (appendTransitions (releaseRouteTrace oldRoute)
       (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) oldLife)))
     (appendTransitions siblingPrefix (appendTransitions (releaseRouteTrace route)
       (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life))) [])
neutralHistories oldRoute oldLife route life = case siblingWholeLicense oldRoute oldLife of
  (aLicense, aClean) => case siblingWholeLicense route life of
    (bLicense, bClean) =>
      (aLicense, bLicense, sharedRegistrationCorrespondence siblingPrefix
         (appendTransitions (releaseRouteTrace oldRoute) (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) oldLife))
         (appendTransitions (releaseRouteTrace route) (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life)) aClean bClean)
