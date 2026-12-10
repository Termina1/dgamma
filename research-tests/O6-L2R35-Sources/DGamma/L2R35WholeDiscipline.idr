module DGamma.L2R35WholeDiscipline

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R23ChainWord
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R33RegistrationPrefix
import DGamma.L2R34Native
import DGamma.L2R34Protocol
import DGamma.L2R27Program
import DGamma.L2R34License
import DGamma.L2R34Release
import DGamma.L2R35LeafSuffix
import DGamma.L2R35TailDiscipline
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Compose the new R34 program's own checked/licensed ten-edge prefix with
||| actual removes, ranked root births and the appended native lifecycle work.
||| The clean list is the literal changed tail, not the original whole word.
export
0 siblingWholeLicense : {roster, removed : List Nat} ->
  {0 cut, end : SystemState Nat Bool (\key => Unit) Unit String} ->
  (route : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
    removed [(4, anchorComponent True), (5, anchorComponent False)] cut) ->
  (life : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) roster cut end) ->
  (RegistrationDiscipline (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries)
    (appendTransitions siblingPrefix (appendTransitions (releaseRouteTrace route)
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life))),
   All (\a => nonChildInsert a = True) (chainWord (appendTransitions (releaseRouteTrace route)
     (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life))))
siblingWholeLicense route life = case leafLifeDiscipline
  (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries) (snd fixtureDictionaries) life of
    (leafLicensed, leafSafe, leafClean) => case releaseAppendDiscipline
      (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries) (snd fixtureDictionaries) route
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life)
      ((1 ** Refl) :: (1 ** Refl) :: []) leafLicensed leafSafe leafClean of
        (tailLicensed, tailSafe, tailClean) =>
          (siblingPrefixLicense _ tailLicensed (tailSafe 0), tailClean)
