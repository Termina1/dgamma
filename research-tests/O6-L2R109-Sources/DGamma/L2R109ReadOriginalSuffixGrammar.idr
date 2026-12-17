module DGamma.L2R109ReadOriginalSuffixGrammar

import DGamma.Calculus
import DGamma.L2R109DecSuffixRequest
import DGamma.L2R109OriginalSuffixGrammar
import DGamma.L2R109OriginalSuffixRefusal
import DGamma.L2R109SuffixRequest

%default total
%unbound_implicits off

||| Read only the original tape syntax. The first unsupported request is
||| returned without running any original or reached evaluator.
export
readOriginalSuffixGrammar : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} ->
  (old : Transitions a z) -> Either (OriginalSuffixRefusal old) (OriginalSuffixGrammar old)
readOriginalSuffixGrammar NoTransitions = Right GrammarEnd
readOriginalSuffixGrammar {a} (MoreTransitions (Fired {afterState = b} ne ke action tag checked) tail) =
  case decSuffixRequest action tag of
    No outside => Left (OutsideGrammar (Fired {before = a} {afterState = b} ne ke action tag checked) tail outside)
    Yes member => case readOriginalSuffixGrammar tail of
      Left refusal => Left (AfterAdmitted (Fired {before = a} {afterState = b} ne ke action tag checked) member refusal)
      Right later => Right (GrammarStep (Fired {before = a} {afterState = b} ne ke action tag checked) member later)
