module DGamma.L2R92PositiveScreenAtPhysicalCut

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R32ProductionCut
import DGamma.L2R71ProductionCutReadback
import DGamma.L2R72PhysicalCut
import DGamma.L2R91ProductionScreenAtSplit

%default total
%unbound_implicits off

||| Lift a positive offset-zero suffix scan to the literal physical cut,
||| with its actual count, split, and any production trail of that same run.
export
0 positiveScreenAtPhysicalCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  {ordinal : Nat} -> (cut : PhysicalCut run ordinal) ->
  (prior : DGamma.CP3.AvailabilityTrace name key world error value run) ->
  (0 suffixPositive : DGamma.CP3.rootCutCompatible name key world error value ne ke comp 0 (productionTape (cutSuffix cut)) = True) ->
  DGamma.CP3.rootCutCompatible name key world error value ne ke comp ordinal prior = True
positiveScreenAtPhysicalCut {name} {key} {world} {error} {value} ne ke comp {first} {last} cut prior suffixPositive =
  trans (productionCutReadback ne ke comp prior _)
    (trans (sym (cong (readTape _) (cutSplit cut)))
      (trans (sym (cong (\n => readTape n (appendTransitions (cutPrefix cut) (cutSuffix cut))) (cutCount cut)))
        (trans (productionScreenAtSplit ne ke comp (cutPrefix cut) (cutSuffix cut)) suffixPositive)))
  where
    0 readTape : Nat -> Transitions first last -> Bool
    readTape n history = DGamma.CP3.rootCutCompatible name key world error value ne ke comp n (productionTape history)
