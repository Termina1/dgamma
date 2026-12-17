module DGamma.L2R66ReleaseTrueFree

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R53Publisher
import DGamma.L2R65OwnerArrival
import DGamma.L2R65ChildBirth
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ChildRelease
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R66RosterDisjoint
import DGamma.L2R66RosterDisjointRead
import DGamma.L2R66ReleaseRosterRestore

%default total
%unbound_implicits off

||| Native Root8 provision guard at the Child7 Remove successor. The
||| starting guard was observed at Child7's birth; the intervening edits
||| are accounted for by the restoration of declarations, not the table.
export
0 releaseTrueFree : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (episode : ReleasedEpisode start provider) ->
  provisionsDisjointFrom {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    @{snd fixtureDictionaries} (componentProvisions (publishingRoot True))
    (bindings (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode)))) = True
releaseTrueFree episode = trans
  (sym (rosterDisjointRead (snd fixtureDictionaries) (componentProvisions (publishingRoot True))
    (bindings (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))))))
  (trans (cong (rosterDisjoint (snd fixtureDictionaries) [True]) (releaseRosterRestore episode))
    (trans (rosterDisjointRead (snd fixtureDictionaries) (componentProvisions (anchorComponent True))
      (bindings (registry (earlyApplicationFinal (opening episode))))) (sourceTrueFree (birth episode))))
