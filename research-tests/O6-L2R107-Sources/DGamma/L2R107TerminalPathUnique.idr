module DGamma.L2R107TerminalPathUnique

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R106UnslottedInput
import DGamma.L2R107SelectedPath
import DGamma.L2R107SelectedStep
import DGamma.L2R107SelectedStepDeterministic
import DGamma.L2R107SelectedTerminal

%default total
%unbound_implicits off

||| All finite terminal paths of the selected relation from the same
||| input have the same literal endpoint and the same length. This is
||| not uniqueness of the certificates or paths as proof objects.
export
0 terminalPathUnique : {0 ne, initialName : DecEq Nat} -> {0 ke, initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 source, leftEnd, rightEnd : UnslottedInput initialName initialKey initial} -> {0 leftCount, rightCount : Nat} ->
  (0 lhs : SelectedPath ne ke source leftEnd leftCount) -> (0 rhs : SelectedPath ne ke source rightEnd rightCount) ->
  (0 leftStop : SelectedTerminal ne ke leftEnd) -> (0 rightStop : SelectedTerminal ne ke rightEnd) ->
  (leftEnd = rightEnd, leftCount = rightCount)
terminalPathUnique PathDone PathDone _ _ = (Refl, Refl)
terminalPathUnique PathDone (PathNext step _) leftStop _ = void (leftStop step)
terminalPathUnique (PathNext step _) PathDone _ rightStop = void (rightStop step)
terminalPathUnique {ne} {ke} {rightEnd} (PathNext left leftRest) (PathNext {steps = count} right rightRest) leftStop rightStop =
  case terminalPathUnique leftRest
    (replace {p = \same => SelectedPath ne ke same rightEnd count} (sym (selectedStepDeterministic left right)) rightRest)
    leftStop rightStop of
      (sameEnd, sameCount) => (sameEnd, cong S sameCount)
