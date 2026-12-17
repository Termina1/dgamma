module DGamma.R286SerialSweepPrefix

import Data.List
import Data.List.Quantifiers
import Data.Nat
import Decidable.Equality
import Prelude.Types
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R279BodyOrchestrationAt
import DGamma.R281ReachedOASuccess
import DGamma.R282HopHistory
import DGamma.R284CertifiedOA
import DGamma.R284MovedLeftSite
import DGamma.R285PendingLeft
import DGamma.R285StoredOrdinal
import DGamma.R285Sweep
import DGamma.R285SweepLast
import DGamma.R285SweepSites
import DGamma.R286AdjacentOriginAt
import DGamma.R286PastSitesAfterHop

%default total
%unbound_implicits off

||| Successful right origins on the actual R285 sweep form the literal
||| consecutive interval starting immediately after the initial pending
||| slot. The same induction maintains the history bound to the terminal
||| pending slot, including when a native attempt refuses there.
public export
0 r286SerialSweepPrefix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} -> {role : R279BodyOrchestrationAt leftBlock leftCell} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  {fuel : Nat} -> {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {pending : R285PendingLeft prior role} -> (run : R285Sweep role rightBlock fuel prior pending) ->
  All (\site => LT site (locatedActionOrdinal (pendingHit pending))) (o19CrossingSites (cursorDerivation prior)) ->
  (map (\site => Builtin.snd (Builtin.snd site)) (r285SweepSites run) =
     iterateN (length (r285SweepSites run)) S (S (locatedActionOrdinal (pendingHit pending))),
   All (\site => LT site (locatedActionOrdinal (pendingHit (DPair.snd (r285SweepLast run)))))
     (o19CrossingSites (cursorDerivation (DPair.fst (r285SweepLast run)))))
r286SerialSweepPrefix R285FuelEnd before = (Refl, before)
r286SerialSweepPrefix (R285Blocked _ _ _) before = (Refl, before)
r286SerialSweepPrefix {prior} {pending} (R285Advanced _ right adjacent _ _ _ seal _ moved _ rest) before =
  case r286SerialSweepPrefix rest (r286PastSitesAfterHop seal moved before) of
    (serial, finalSites) =>
      (cong2 (::) (r286AdjacentOriginAt prior (locatedActionOrdinal (pendingHit pending))
        (S (locatedActionOrdinal (pendingHit pending))) Refl before right adjacent)
        (trans serial (cong (iterateN (length (r285SweepSites rest)) S) (cong S (movedLeftAt moved)))),
       finalSites)
