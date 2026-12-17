module DGamma.Section3Lemma35

import DGamma.Core
import DGamma.Coeffects
import DGamma.Unified

%default total

TestWord : {value : Type} -> OperationSuite value -> Type
TestWord {value} suite = List (TestStep (OpCode suite) (Argument suite) value)

Trace : OperationSuite value -> Type
Trace suite = Maybe (List (Observation (OpCode suite) (Outcome suite)))

forwardSuffix : {value : Type} -> (suite : OperationSuite value) ->
  (op : OpCode suite) -> Maybe (value, PartialMap value, Outcome suite op) ->
  TestWord suite -> Trace suite
forwardSuffix suite op Nothing rest = Nothing
forwardSuffix suite op (Just (next, _, outcome)) rest =
  map (Observed op outcome ::) (runTest suite next rest)

0 testForward : {value : Type} -> (suite : OperationSuite value) ->
  (op : OpCode suite) -> (arg : Argument suite op) -> (start : value) ->
  (result : Maybe (value, PartialMap value, Outcome suite op)) ->
  applyOperation suite op arg start = result -> (rest : TestWord suite) ->
  runTest suite start (ForwardStep op arg :: rest) = forwardSuffix suite op result rest
testForward suite op arg start Nothing ran rest = rewrite ran in Refl
testForward suite op arg start (Just (next, undo, outcome)) ran rest = rewrite ran in Refl

partialSuffix : {value : Type} -> (suite : OperationSuite value) ->
  Maybe value -> TestWord suite -> Trace suite
partialSuffix suite Nothing rest = Nothing
partialSuffix suite (Just start) rest = runTest suite start rest

inverseSuffix : {value : Type} -> (suite : OperationSuite value) ->
  {op : OpCode suite} -> Maybe (value, PartialMap value, Outcome suite op) ->
  value -> TestWord suite -> Trace suite
inverseSuffix suite Nothing probe rest = Nothing
inverseSuffix suite (Just (_, undo, _)) probe rest =
  partialSuffix suite (undo probe) rest

0 testFixed : {value : Type} -> (suite : OperationSuite value) ->
  (op : OpCode suite) -> (arg : Argument suite op) -> (origin, start : value) ->
  (result : Maybe (value, PartialMap value, Outcome suite op)) ->
  applyOperation suite op arg origin = result -> (rest : TestWord suite) ->
  runTest suite start (FixedInverseStep op arg origin :: rest) =
    inverseSuffix suite {op} result start rest
testFixed suite op arg origin start Nothing ran rest = rewrite ran in Refl
testFixed suite op arg origin start (Just (next, undo, outcome)) ran rest
  with (undo start) proof undone
  testFixed suite op arg origin start (Just (next, undo, outcome)) ran rest | Nothing =
    rewrite ran in rewrite undone in Refl
  testFixed suite op arg origin start (Just (next, undo, outcome)) ran rest | Just prior =
    rewrite ran in rewrite undone in Refl

0 testYielded : {value : Type} -> (suite : OperationSuite value) ->
  (op : OpCode suite) -> (arg : Argument suite op) -> (start, probe : value) ->
  (result : Maybe (value, PartialMap value, Outcome suite op)) ->
  applyOperation suite op arg start = result -> (rest : TestWord suite) ->
  runTest suite start (YieldedInverseStep op arg probe :: rest) =
    inverseSuffix suite {op} result probe rest
testYielded suite op arg start probe Nothing ran rest = rewrite ran in Refl
testYielded suite op arg start probe (Just (next, undo, outcome)) ran rest
  with (undo probe) proof undone
  testYielded suite op arg start probe (Just (next, undo, outcome)) ran rest | Nothing =
    rewrite ran in rewrite undone in Refl
  testYielded suite op arg start probe (Just (next, undo, outcome)) ran rest | Just prior =
    rewrite ran in rewrite undone in Refl

0 partialFromTests : {value : Type} -> (suite : OperationSuite value) ->
  (left, right : Maybe value) ->
  ((rest : TestWord suite) -> partialSuffix suite left rest = partialSuffix suite right rest) ->
  PartialIndistinguishable suite left right
partialFromTests suite Nothing Nothing same = BothTestsUndefined
partialFromTests suite (Just left) (Just right) same = BothTestsDefined same
partialFromTests suite Nothing (Just right) same = absurd (same [])
partialFromTests suite (Just left) Nothing same = absurd (same [])

0 sameOutcome : {value : Type} -> (suite : OperationSuite value) ->
  {op : OpCode suite} -> {left, right : Outcome suite op} ->
  Just [Observed {outcome = Outcome suite} op left] =
  Just [Observed {outcome = Outcome suite} op right] -> left = right
sameOutcome suite Refl = Refl

0 stripOutcome : {a : Type} -> {leftItem, rightItem : a} -> (left, right : Maybe (List a)) ->
  leftItem = rightItem -> map (leftItem ::) left = map (rightItem ::) right -> left = right
stripOutcome Nothing Nothing sameItem same = Refl
stripOutcome Nothing (Just right) sameItem same = absurd same
stripOutcome (Just left) Nothing sameItem same = absurd same
stripOutcome (Just left) (Just left) Refl Refl = Refl

0 respectsFixedInverse : {value : Type} -> (suite : OperationSuite value) ->
  (op : OpCode suite) -> (arg : Argument suite op) -> (origin, next : value) ->
  (undo : PartialMap value) -> (outcome : Outcome suite op) ->
  applyOperation suite op arg origin = Just (next, undo, outcome) ->
  PartialMapPreservesIndistinguishability suite undo
respectsFixedInverse suite op arg origin next undo outcome ran {x} {y} same =
  partialFromTests suite (undo x) (undo y) $ \rest =>
    trans (sym (testFixed suite op arg origin x (Just (next, undo, outcome)) ran rest))
      (trans (same (FixedInverseStep op arg origin :: rest))
        (testFixed suite op arg origin y (Just (next, undo, outcome)) ran rest))

0 compareForwardTests : {value : Type} -> (suite : OperationSuite value) ->
  (op : OpCode suite) -> (arg : Argument suite op) -> {left, right : value} ->
  {leftResult, rightResult : Maybe (value, PartialMap value, Outcome suite op)} ->
  applyOperation suite op arg left = leftResult ->
  applyOperation suite op arg right = rightResult ->
  Indistinguishable suite left right -> (rest : TestWord suite) ->
  forwardSuffix suite op leftResult rest = forwardSuffix suite op rightResult rest
compareForwardTests suite op arg {left} {right} {leftResult} {rightResult} ranL ranR same rest =
  trans (sym (testForward suite op arg left leftResult ranL rest))
    (trans (same (ForwardStep op arg :: rest))
      (testForward suite op arg right rightResult ranR rest))

0 respectResults : {value : Type} -> (suite : OperationSuite value) ->
  (op : OpCode suite) -> (arg : Argument suite op) -> {left, right : value} ->
  (leftResult, rightResult : Maybe (value, PartialMap value, Outcome suite op)) ->
  applyOperation suite op arg left = leftResult ->
  applyOperation suite op arg right = rightResult ->
  Indistinguishable suite left right -> IndistResultAgreement suite {op} leftResult rightResult
respectResults suite op arg Nothing Nothing ranL ranR same = IndistResultsUndefined
respectResults suite op arg Nothing (Just (next, undo, outcome)) ranL ranR same =
  absurd (compareForwardTests suite op arg ranL ranR same [])
respectResults suite op arg (Just (next, undo, outcome)) Nothing ranL ranR same =
  absurd (compareForwardTests suite op arg ranL ranR same [])
respectResults suite op arg {left} {right}
    (Just (nextL, undoL, outL)) (Just (nextR, undoR, outR)) ranL ranR same =
  let outcomes = sameOutcome suite {op} (compareForwardTests suite op arg ranL ranR same [])
   in IndistResultsDefined outcomes
        (\rest => stripOutcome (runTest suite nextL rest) (runTest suite nextR rest)
          (cong (Observed {outcome = Outcome suite} op) outcomes)
          (compareForwardTests suite op arg ranL ranR same rest))
        (\probe => partialFromTests suite (undoL probe) (undoR probe) $ \rest =>
          trans (sym (testYielded suite op arg left probe _ ranL rest))
            (trans (same (YieldedInverseStep op arg probe :: rest))
              (testYielded suite op arg right probe _ ranR rest)))
        (respectsFixedInverse suite op arg left nextL undoL outL ranL)
        (respectsFixedInverse suite op arg right nextR undoR outR ranR)

||| Lemma 35(1): an operation, its concrete inverses and its yielded inverse
||| observations all preserve indistinguishability, by prefixing the test word.
export
0 operationsRespectIndistinguishability : {value : Type} ->
  (suite : OperationSuite value) -> OperationsRespectIndistinguishability suite
operationsRespectIndistinguishability suite op arg {left} {right} same
  with ((applyOperation suite op arg left, applyOperation suite op arg right)) proof ran
  operationsRespectIndistinguishability suite op arg {left} {right} same | (resultL, resultR) =
    rewrite cong fst ran in rewrite cong snd ran in
      respectResults suite op arg resultL resultR (cong fst ran) (cong snd ran) same

||| Equality of every test's observations is an equivalence on values.
public export
indistinguishabilityEquivalence : {value : Type} ->
  (suite : OperationSuite value) -> Equivalence value
indistinguishabilityEquivalence suite = MkEquivalence (Indistinguishable suite)
  (\_, _ => Refl)
  (\same, rest => sym (same rest))
  (\first, second, rest => trans (first rest) (second rest))

TailAgreement : {value : Type} -> (suite : OperationSuite value) ->
  (value -> value -> Type) -> TestWord suite -> Type
TailAgreement {value} suite candidate rest = {left, right : value} ->
  candidate left right -> runTest suite left rest = runTest suite right rest

0 partialSuffixAgrees : {value : Type} -> (suite : OperationSuite value) ->
  {candidate : value -> value -> Type} -> (rest : TestWord suite) ->
  {left, right : Maybe value} -> PartialRelated value candidate left right ->
  TailAgreement suite candidate rest ->
  partialSuffix suite left rest = partialSuffix suite right rest
partialSuffixAgrees suite rest PartialUndefined tailAgrees = Refl
partialSuffixAgrees suite rest (PartialDefined related) tailAgrees = tailAgrees related

0 candidateForward : {value : Type} -> (suite : OperationSuite value) ->
  {candidate : value -> value -> Type} -> (op : OpCode suite) -> (rest : TestWord suite) ->
  {left, right : Maybe (value, PartialMap value, Outcome suite op)} ->
  CandidateResultAgreement candidate left right -> TailAgreement suite candidate rest ->
  forwardSuffix suite op left rest = forwardSuffix suite op right rest
candidateForward suite op rest CandidateUndefined tailAgrees = Refl
candidateForward suite op rest (CandidateDefined Refl nexts _ _ _) tailAgrees =
  cong (map (Observed {outcome = Outcome suite} op _ ::)) (tailAgrees nexts)

0 candidateFixed : {value : Type} -> (suite : OperationSuite value) ->
  {candidate : value -> value -> Type} -> {op : OpCode suite} ->
  {left, right : Maybe (value, PartialMap value, Outcome suite op)} ->
  CandidateResultAgreement candidate left right ->
  {x, y : value} -> candidate x y -> (rest : TestWord suite) ->
  TailAgreement suite candidate rest ->
  inverseSuffix suite {op} left x rest = inverseSuffix suite {op} left y rest
candidateFixed suite CandidateUndefined related rest tailAgrees = Refl
candidateFixed suite (CandidateDefined _ _ _ respects _) related rest tailAgrees =
  partialSuffixAgrees suite rest (respects related) tailAgrees

0 candidateYielded : {value : Type} -> (suite : OperationSuite value) ->
  {candidate : value -> value -> Type} -> {op : OpCode suite} ->
  {left, right : Maybe (value, PartialMap value, Outcome suite op)} ->
  CandidateResultAgreement candidate left right ->
  (probe : value) -> (rest : TestWord suite) -> TailAgreement suite candidate rest ->
  inverseSuffix suite {op} left probe rest = inverseSuffix suite {op} right probe rest
candidateYielded suite CandidateUndefined probe rest tailAgrees = Refl
candidateYielded suite (CandidateDefined _ _ yields _ _) probe rest tailAgrees =
  partialSuffixAgrees suite rest (yields probe) tailAgrees

||| Lemma 35(2): carry a respected candidate relation through every letter.
export
0 coarsestRespectedEquivalence : {value : Type} ->
  (suite : OperationSuite value) -> CoarsestRespectedEquivalence suite
coarsestRespectedEquivalence suite candidate self respects = go
  where
  0 go : {x, y : value} -> candidate x y -> Indistinguishable suite x y
  go related [] = Refl
  go {x} {y} related (ForwardStep op arg :: rest) =
    trans (testForward suite op arg x _ Refl rest)
      (trans (candidateForward suite op rest (respects op arg related)
                (\nexts => go nexts rest))
             (sym (testForward suite op arg y _ Refl rest)))
  go {x} {y} related (FixedInverseStep op arg origin :: rest) =
    trans (testFixed suite op arg origin x _ Refl rest)
      (trans (candidateFixed suite {op} (respects op arg (self origin)) related rest
                (\nexts => go nexts rest))
             (sym (testFixed suite op arg origin y _ Refl rest)))
  go {x} {y} related (YieldedInverseStep op arg probe :: rest) =
    trans (testYielded suite op arg x probe _ Refl rest)
      (trans (candidateYielded suite {op} (respects op arg related) probe rest
                (\nexts => go nexts rest))
             (sym (testYielded suite op arg y probe _ Refl rest)))

namespace NonReflexiveCandidate
  undoSingle : PartialMap (Maybe Bool)
  undoSingle (Just False) = Just Nothing
  undoSingle _ = Nothing

  forward : () -> Maybe Bool -> Maybe (Maybe Bool, PartialMap (Maybe Bool), ())
  forward () Nothing = Just (Just False, undoSingle, ())
  forward () (Just _) = Nothing

  0 recovers : (arg : ()) -> (before, after : Maybe Bool) ->
    (undo : PartialMap (Maybe Bool)) -> (outcome : ()) ->
    forward arg before = Just (after, undo, outcome) -> undo after = Just before
  recovers () Nothing (Just False) _ () Refl = Refl
  recovers () (Just _) _ _ _ ran = absurd ran

  0 respectsEquality : (arg : ()) -> {left, right : Maybe Bool} -> left = right ->
    OperationResultsRelated EqEquivalence (forward arg left) (forward arg right)
  respectsEquality () {left = Nothing} Refl =
    ResultsDefined Refl Refl (\Refl => undoRefl _)
    where
    0 undoRefl : (x : Maybe Bool) -> PartialRelated (Maybe Bool) (\a, b => a = b)
      (undoSingle x) (undoSingle x)
    undoRefl Nothing = PartialUndefined
    undoRefl (Just False) = PartialDefined Refl
    undoRefl (Just True) = PartialUndefined
  respectsEquality () {left = Just _} Refl = ResultsUndefined

  exampleSuite : OperationSuite (Maybe Bool)
  exampleSuite = MkOperationSuite EqEquivalence () (const ()) (const ())
    (\() => MkCoeffectOperation EqEquivalence forward recovers respectsEquality)
    (\() => Refl)

  data OnlyOnePair : Maybe Bool -> Maybe Bool -> Type where
    OnlyPair : OnlyOnePair (Just False) (Just True)

  0 respectsPair : (op : OpCode NonReflexiveCandidate.exampleSuite) ->
    (arg : Argument NonReflexiveCandidate.exampleSuite op) ->
    {left, right : Maybe Bool} -> OnlyOnePair left right ->
    CandidateResultAgreement OnlyOnePair
      (applyOperation NonReflexiveCandidate.exampleSuite op arg left)
      (applyOperation NonReflexiveCandidate.exampleSuite op arg right)
  respectsPair () () OnlyPair = CandidateUndefined

  ||| Refutes the old alias without reflexivity, not the paper's equivalence claim.
  ||| The forward is undefined at both related inputs; the inverse at `Nothing`
  ||| succeeds at `Just False` and fails at `Just True`.
  export
  0 unrestrictedCoarsenessRefuted : Not
    ((suite : OperationSuite (Maybe Bool)) ->
      (candidate : Maybe Bool -> Maybe Bool -> Type) ->
      ((op : OpCode suite) -> (arg : Argument suite op) ->
        {left, right : Maybe Bool} -> candidate left right ->
        CandidateResultAgreement candidate (applyOperation suite op arg left)
                                           (applyOperation suite op arg right)) ->
      {left, right : Maybe Bool} -> candidate left right -> Indistinguishable suite left right)
  unrestrictedCoarsenessRefuted coarsest = absurd
    (coarsest exampleSuite OnlyOnePair respectsPair OnlyPair [FixedInverseStep () () Nothing])
