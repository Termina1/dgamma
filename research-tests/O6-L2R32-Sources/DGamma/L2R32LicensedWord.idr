module DGamma.L2R32LicensedWord

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R6Iteration
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R23ChainWord
import DGamma.L2R26WordBirth
import DGamma.L2R27Native
import DGamma.L2R27Program
import DGamma.L2R28InternalSchedules
import DGamma.L2R29LinkedSiblingRun
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RouteWords
import DGamma.L2R32LocatedWord
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Expected whole native word with A removed last. This is only an action
||| inventory; the route below authenticates it, including both checked roots.
public export
licensedALastWord : List (Action Nat Bool (\key => Unit) Unit String)
licensedALastWord = [OInsert 0 Root registeredParent, LBegin 0, OInsert 1 (ChildOf 0) (anchorComponent True), LAdvance 0,
  OInsert 2 (ChildOf 0) (anchorComponent False), LAdvance 0, ORetire 1, ORetire 2, ORemove 2, ORemove 1,
  OInsert 4 Root (anchorComponent True), OInsert 5 Root (anchorComponent False)]

||| Read the whole word off the native prefix and that very replayed route.
export
0 licensedALastReadsWord : {final : SystemState Nat Bool (\key => Unit) Unit String} ->
  (run : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (controlScheduleState False 1))
    [2,1] [(4, anchorComponent True), (5, anchorComponent False)] final) ->
  chainWord (appendTransitions prefixThroughSiblingRetirements (releaseRouteTrace run)) = licensedALastWord
licensedALastReadsWord run = trans (chainWordAppend prefixThroughSiblingRetirements (releaseRouteTrace run))
  (cong (chainWord prefixThroughSiblingRetirements ++) (trans
    (sym (trailChainWord (nativeTrailOfChain (releaseRouteTrace run)))) (releaseRouteWord run)))
