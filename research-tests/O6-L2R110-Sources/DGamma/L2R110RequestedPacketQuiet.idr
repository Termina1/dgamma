module DGamma.L2R110RequestedPacketQuiet

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R32PhysicalCuts
import DGamma.L2R74ReleaseGuardFalse
import DGamma.L2R74ReleaseQuietCuts
import DGamma.L2R108OldRequestWord
import DGamma.L2R109RequestedTape
import DGamma.L2R109RequestedHead
import DGamma.L2R110FiveQuietCuts

%default total
%unbound_implicits off

||| Use a request-indexed readback to recover the literal five cells.
||| No evaluator runs, no reconstruction at independently supplied states.
export
0 requestedPacketQuiet : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, child : name) ->
  (seed, comp : Component key value world error) ->
  {first, a, z : SystemState name key value world error} -> (past : Transitions first a) ->
  {0 tape : Transitions a z} ->
  (0 empty : dependencies (componentProvisions comp) = []) ->
  RequestedTape tape (oldRequestWord owner child comp) -> ReleaseQuietCuts ne ke seed past tape
requestedPacketQuiet ne ke owner child seed comp past empty cells =
  onRequestedHead cells (\ins, _, il, it, more1, s1 =>
    onRequestedHead more1 (\begin, _, bl, bt, more2, s2 =>
      onRequestedHead more2 (\finish, _, fl, ft, more3, s3 =>
        onRequestedHead more3 (\retire, _, tl, tt, more4, s4 =>
          onRequestedHead more4 (\remove, _, ml, _, more5, s5 => case more5 of
            RequestsEnd => replace {p = ReleaseQuietCuts ne ke seed past}
              (trans (cong (MoreTransitions ins) (trans (cong (MoreTransitions begin)
                (trans (cong (MoreTransitions finish) (trans (cong (MoreTransitions retire) s5) s4)) s3)) s2)) s1)
              (fiveQuietCuts ne ke owner child seed comp past ins begin finish retire remove il it bl bt fl ft tl tt ml empty))))))
