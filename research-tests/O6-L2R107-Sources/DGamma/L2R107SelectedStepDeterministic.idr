module DGamma.L2R107SelectedStepDeterministic

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R103PhysicalDiscoveryResult
import DGamma.L2R105AdvanceInput
import DGamma.L2R105DiscoveryInput
import DGamma.L2R105RunInput
import DGamma.L2R105SuccessAsResult
import DGamma.L2R105TrialSuccess
import DGamma.L2R106RequestAt
import DGamma.L2R106UnslottedInput
import DGamma.L2R106WithoutSlot
import DGamma.L2R107LiteralSuccessInjective
import DGamma.L2R107SelectedOrdinalUnique
import DGamma.L2R107SelectedStep

%default total
%unbound_implicits off

||| Equality of the actual advanced unslotted inputs, including indexed
||| tape and availability. Both calls keep exactly the source's trail
||| and the same two decision pairs.
export
0 selectedStepDeterministic : {0 ne, initialName : DecEq Nat} -> {0 ke, initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 source, leftEnd, rightEnd : UnslottedInput initialName initialKey initial} -> {0 left, right : Nat} ->
  SelectedStep ne ke source left leftEnd -> SelectedStep ne ke source right rightEnd -> leftEnd = rightEnd
selectedStepDeterministic {ne} {ke} {source} {left} {rightEnd} first second =
  atOneOrdinal first
    (replace {p = \slot => SelectedStep ne ke source slot rightEnd} (sym (selectedOrdinalUnique first second)) second)
  where
    0 atOneOrdinal : {0 x, y : UnslottedInput initialName initialKey initial} ->
      SelectedStep ne ke source left x -> SelectedStep ne ke source left y -> x = y
    atOneOrdinal (LiteralStep firstSuccess firstLiteral) (LiteralStep secondSuccess secondLiteral) =
      cong (\observed => withoutSlot (advanceInput (requestAt source left) observed))
        (literalSuccessInjective (checkedTape source) firstSuccess secondSuccess (trans (sym firstLiteral) secondLiteral))
