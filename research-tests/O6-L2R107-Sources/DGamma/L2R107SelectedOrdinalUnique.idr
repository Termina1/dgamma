module DGamma.L2R107SelectedOrdinalUnique

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R105TrialSuccess
import DGamma.L2R106FoundFive
import DGamma.L2R106SuccessFiveSite
import DGamma.L2R106SuccessOnlyCandidate
import DGamma.L2R106UnslottedInput
import DGamma.L2R107SelectedStep

%default total
%unbound_implicits off

||| Once any request succeeds its own historical Child5 occurrence pins
||| the successful ordinal of every other request on this source.
export
0 selectedOrdinalUnique : {0 ne, initialName : DecEq Nat} -> {0 ke, initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 source, leftEnd, rightEnd : UnslottedInput initialName initialKey initial} ->
  {0 left, right : Nat} -> SelectedStep ne ke source left leftEnd -> SelectedStep ne ke source right rightEnd -> left = right
selectedOrdinalUnique {source} (LiteralStep leftSuccess _) (LiteralStep rightSuccess _) =
  trans (successOnlyCandidate (tapeUnique source) (successFiveSite leftSuccess) leftSuccess)
    (sym (successOnlyCandidate (tapeUnique source) (successFiveSite leftSuccess) rightSuccess))
