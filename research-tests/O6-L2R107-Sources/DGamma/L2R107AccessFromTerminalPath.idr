module DGamma.L2R107AccessFromTerminalPath

import Control.WellFounded
import Data.DPair
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R106UnslottedInput
import DGamma.L2R107SelectedPath
import DGamma.L2R107SelectedStep
import DGamma.L2R107SelectedStepDeterministic
import DGamma.L2R107SelectedSuccessor
import DGamma.L2R107SelectedTerminal

%default total
%unbound_implicits off

||| Follow any outgoing edge, not just the stored one. Determinism
||| transports accessibility from the stored next input to that edge's
||| actual next input; at the last input no edge exists.
export
0 accessFromTerminalPath : {0 ne, initialName : DecEq Nat} -> {0 ke, initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 source, reached : UnslottedInput initialName initialKey initial} -> {0 successes : Nat} ->
  (0 path : SelectedPath ne ke source reached successes) ->
  (0 stopped : SelectedTerminal ne ke reached) -> Accessible (SelectedSuccessor ne ke) source
accessFromTerminalPath PathDone stopped = Access (\_, (Evidence _ step) => void (stopped step))
accessFromTerminalPath {ne} {ke} (PathNext first rest) stopped = Access (\_, (Evidence _ step) =>
  replace {p = Accessible (SelectedSuccessor ne ke)} (selectedStepDeterministic first step)
    (accessFromTerminalPath rest stopped))
