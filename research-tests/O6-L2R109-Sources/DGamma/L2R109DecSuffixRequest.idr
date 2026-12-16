module DGamma.L2R109DecSuffixRequest

import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R72RuleCode
import DGamma.L2R72RuleDecode
import DGamma.L2R72RuleCodeRoundTrip
import DGamma.L2R109SuffixRequest

%default total
%unbound_implicits off

||| Inspect the actual native action and tag. This classifier does not
||| call the checked evaluator, on either boundary.
export
decSuffixRequest : {name, key, world, error : Type} -> {value : key -> Type} ->
  (action : Action name key value world error) ->
  (tag : RuleTag) -> Dec (SuffixRequest action tag)
decSuffixRequest (OInsert actor Root component) tag =
  case decEq @{the (DecEq Nat) %search} (ruleCode tag) (ruleCode OInsertTag) of
    Yes same => case sameTag tag OInsertTag same of
      Refl => Yes (SuffixRoot actor component)
    No different => No (rejectRoot different)
  where
    sameTag : (observed, expected : RuleTag) -> ruleCode observed = ruleCode expected -> observed = expected
    sameTag observed expected eq = justInjective (trans (sym (ruleCodeRoundTrip observed))
      (trans (cong ruleDecode eq) (ruleCodeRoundTrip expected)))

    rejectRoot : {actual : RuleTag} -> Not (ruleCode actual = ruleCode OInsertTag) ->
      Not (SuffixRequest (OInsert actor Root component) actual)
    rejectRoot different (SuffixRoot _ _) = different Refl
decSuffixRequest {key} {world} {error} {value} (ORetire actor) tag =
  case decEq @{the (DecEq Nat) %search} (ruleCode tag) (ruleCode ORetireTag) of
    Yes same => case justInjective (trans (sym (ruleCodeRoundTrip tag))
      (trans (cong ruleDecode same) (ruleCodeRoundTrip ORetireTag))) of
        Refl => Yes (SuffixRetire actor)
    No different => No (rejectRetire different)
  where
    rejectRetire : {actual : RuleTag} -> Not (ruleCode actual = ruleCode ORetireTag) ->
      Not (SuffixRequest {key} {world} {error} {value} (ORetire actor) actual)
    rejectRetire different (SuffixRetire _) = different Refl
decSuffixRequest (OInsert _ (ChildOf _) _) _ = No (\case (SuffixRoot _ _) impossible)
decSuffixRequest (ORemove _) _ = No (\case (SuffixRoot _ _) impossible)
decSuffixRequest (LBegin _) _ = No (\case (SuffixRoot _ _) impossible)
decSuffixRequest (LAdvance _) _ = No (\case (SuffixRoot _ _) impossible)
decSuffixRequest (LDivert _) _ = No (\case (SuffixRoot _ _) impossible)
decSuffixRequest (LLeave _) _ = No (\case (SuffixRoot _ _) impossible)
decSuffixRequest (LUnload _) _ = No (\case (SuffixRoot _ _) impossible)
