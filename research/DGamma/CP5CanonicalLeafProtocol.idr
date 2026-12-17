module DGamma.CP5CanonicalLeafProtocol

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import Data.List.Elem
import Data.Maybe
import Data.Nat

%default total

public export
untaggedProgram : List (StepEffect key value world error deps provision) -> Bool
untaggedProgram [] = True
untaggedProgram (step :: rest) = isNothing (registrationYieldTag step) && untaggedProgram rest

private
0 untaggedMember : (program : List (StepEffect key value world error deps provision)) ->
  (step : StepEffect key value world error deps provision) -> Elem step program ->
  untaggedProgram program = True -> isNothing (registrationYieldTag step) = True
untaggedMember (step :: rest) step Here checked =
  boolAndLeft (isNothing (registrationYieldTag step)) (untaggedProgram rest) checked
untaggedMember (other :: rest) step (There next) checked =
  untaggedMember rest step next (boolAndRight (isNothing (registrationYieldTag other)) (untaggedProgram rest) checked)

public export
leafRank : Component key value world error -> Maybe Nat
leafRank (MkComponent deps provide program) = case dependencies deps of
  [] => Just (if untaggedProgram program then 1 else 0)
  _ :: _ => Nothing

public export
leafRegistrationProtocol :
  (catalog : (tag : Nat) -> Maybe (component : Component key value world error **
    (dependencies (componentDependencies component) = [], untaggedProgram (componentProgram component) = True))) ->
  RegistrationProtocol key value world error
leafRegistrationProtocol catalog = MkRegistrationProtocol lookup leafRank ranks noPrecedence
  where
    lookup : Nat -> Maybe (Component key value world error)
    lookup tag = map DPair.fst (catalog tag)

    0 childIsLeaf : (tag : Nat) -> (child : Component key value world error) ->
      lookup tag = Just child -> leafRank child = Just 1
    childIsLeaf tag child chosen with (catalog tag)
      childIsLeaf tag child Refl | Nothing impossible
      childIsLeaf tag child chosen | Just (catalogChild ** (noDeps, noYields)) =
        case chosen of
          Refl => compute child noDeps noYields
      where
        0 compute : (c : Component key value world error) ->
          dependencies (componentDependencies c) = [] -> untaggedProgram (componentProgram c) = True -> leafRank c = Just 1
        compute (MkComponent d p prog) none notag = rewrite none in rewrite notag in Refl

    0 taggedRank : (parent : Component key value world error) ->
      (step : StepEffect key value world error (dependencies (componentDependencies parent)) (componentProvisions parent)) ->
      (tag, rank : Nat) -> Elem step (componentProgram parent) -> leafRank parent = Just rank ->
      registrationYieldTag step = Just tag -> rank = 0
    taggedRank (MkComponent deps provide program) step tag rank present ranked yields with (dependencies deps)
      taggedRank (MkComponent deps provide program) step tag rank present Refl yields | _ :: _ impossible
      taggedRank (MkComponent deps provide program) step tag rank present ranked yields | [] with (untaggedProgram program) proof checked
        taggedRank (MkComponent deps provide program) step tag rank present ranked yields | [] | True =
          void (absurd (trans (sym (cong isNothing yields)) (untaggedMember program step present checked)))
        taggedRank (MkComponent deps provide program) step tag rank present ranked yields | [] | False = sym (justInjective (replace {p = \b => Just (if b then 1 else 0) = Just rank} checked ranked))

    0 ranks : (parent, child : Component key value world error) ->
      (step : StepEffect key value world error (dependencies (componentDependencies parent)) (componentProvisions parent)) ->
      (tag, p, c : Nat) -> Elem step (componentProgram parent) -> leafRank parent = Just p -> leafRank child = Just c ->
      registrationYieldTag step = Just tag -> lookup tag = Just child -> LT p c
    ranks parent child step tag p c present pRank cRank yield cataloged =
      rewrite taggedRank parent step tag p present pRank yield in
      rewrite justInjective (trans (sym cRank) (childIsLeaf tag child cataloged)) in LTESucc LTEZero

    0 noPrecedence : (provider, consumer : Component key value world error) ->
      (p, c : Nat) -> leafRank provider = Just p -> leafRank consumer = Just c -> (k : key) ->
      Elem k (dependencies (componentProvisions provider)) -> Elem k (dependencies (componentDependencies consumer)) -> LT p c
    noPrecedence provider (MkComponent deps provide program) p c pRank cRank k provides needs with (dependencies deps)
      noPrecedence provider (MkComponent deps provide program) p c pRank cRank k provides Here | [] impossible
      noPrecedence provider (MkComponent deps provide program) p c pRank cRank k provides (There _) | [] impossible
      noPrecedence provider (MkComponent deps provide program) p c pRank Refl k provides needs | _ :: _ impossible
