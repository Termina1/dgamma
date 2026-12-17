module DGamma.CP5Def60UnitTheoremCounterexample

import Data.List
import Data.List.Elem
import DGamma.Core
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Effects
import DGamma.CP5PrintedDef60
import DGamma.CP5Def60UnitPaperRules
import DGamma.Unified

%default total
%unbound_implicits off

public export
data Rule = Insert Owner | Retire Supplier | Remove Supplier
  | Begin Owner | Finish Owner | Leave Owner | Unload Owner

sourceIsPresent : Supplier -> Maybe Supplier -> Bool
sourceIsPresent n Nothing = False
sourceIsPresent n (Just m) = sameSupplier n m

ownerOf : SupplyFiber -> Maybe Supplier
ownerOf NoSupply = Nothing
ownerOf (SupplyIdle n _ _) = Just n
ownerOf (SupplyLoading n _ _) = Just n
ownerOf (SupplyActive n _) = Just n
ownerOf (SupplyLeaving n _ _) = Just n

activeSource : SupplyFiber -> Maybe Supplier
activeSource (SupplyActive n _) = Just n
activeSource _ = Nothing

installedSource : SupplyFiber -> Maybe Supplier
installedSource NoSupply = Nothing
installedSource (SupplyIdle _ _ _) = Nothing
installedSource (SupplyLoading n _ _) = Just n
installedSource (SupplyActive n _) = Just n
installedSource (SupplyLeaving n _ _) = Just n

committedSource : ClientFiber -> Maybe Supplier
committedSource NoClient = Nothing
committedSource (ClientIdle _) = Nothing
committedSource (ClientLoading n _) = Just n
committedSource (ClientActive n _) = Just n
committedSource (ClientLeaving n _) = Just n

public export
wellFormed : State -> Bool
wellFormed (St _ c p) = case committedSource c of
  Nothing => True
  Just n => sourceIsPresent n (installedSource p)

public export
quiescent : State -> Bool
quiescent (St _ c p) = quietConsumer c (activeSource p) && quietSupply p
  where
    quietConsumer : ClientFiber -> Maybe Supplier -> Bool
    quietConsumer NoClient _ = True
    quietConsumer (ClientIdle _) Nothing = True
    quietConsumer (ClientActive n _) actual = sourceIsPresent n actual
    quietConsumer _ _ = False

    quietSupply : SupplyFiber -> Bool
    quietSupply NoSupply = True
    quietSupply (SupplyIdle _ retired _) = retired
    quietSupply (SupplyActive _ retired) = not retired
    quietSupply _ = False

setRetired : SupplyFiber -> SupplyFiber
setRetired NoSupply = NoSupply
setRetired (SupplyIdle n _ x) = SupplyIdle n True x
setRetired (SupplyLoading n _ x) = SupplyLoading n True x
setRetired (SupplyActive n _) = SupplyActive n True
setRetired (SupplyLeaving n _ x) = SupplyLeaving n True x

-- Table 1, on these singleton programs. `Finish` consumes the actual
-- iteration's effect state, which still has Loading controls, then edits
-- only its lifecycle. The accumulated inverse is id in this model.
public export
stepRule : Rule -> State -> Maybe State
stepRule (Insert Consumer) (St w NoClient p) = Just (St w (ClientIdle Nothing) p)
stepRule (Insert (Supply n)) (St w c NoSupply) = Just (St w c (SupplyIdle n False False))
stepRule (Retire n) (St w c p) = if sourceIsPresent n (ownerOf p)
  then Just (St w c (setRetired p)) else Nothing
stepRule (Remove n) (St w c (SupplyIdle actual True _)) = if sameSupplier n actual
  then Just (St w c NoSupply) else Nothing
stepRule (Begin Consumer) (St w (ClientIdle row) p) = case activeSource p of
  Nothing => Nothing
  Just n => Just (St w (ClientLoading n row) p)
stepRule (Begin (Supply n)) (St w c (SupplyIdle who False row)) = if sameSupplier n who
  then Just (St w c (SupplyLoading who False row)) else Nothing
stepRule (Finish Consumer) before@(St _ (ClientLoading view _) p) =
  if sourceIsPresent view (activeSource p) then
    case iteration Consumer () before of
      Just result => case yieldedState result of
        St w (ClientLoading n (Just x)) p' => Just (St w (ClientActive n x) p')
        _ => Nothing
      Nothing => Nothing
  else Nothing
stepRule (Finish (Supply n)) before@(St _ _ (SupplyLoading who False _)) =
  if sameSupplier n who then
    case iteration (Supply n) () before of
      Just result => case yieldedState result of
        St w c (SupplyLoading source False True) => Just (St w c (SupplyActive source False))
        _ => Nothing
      Nothing => Nothing
  else Nothing
stepRule (Leave Consumer) (St w (ClientActive n x) p) = if sourceIsPresent n (activeSource p)
  then Nothing else Just (St w (ClientLeaving n (Just x)) p)
stepRule (Leave (Supply n)) (St w c (SupplyActive who True)) = if sameSupplier n who
  then Just (St w c (SupplyLeaving who True True)) else Nothing
stepRule (Unload Consumer) (St w (ClientLeaving _ row) p) = Just (St w (ClientIdle row) p)
stepRule (Unload (Supply n)) (St w c (SupplyLeaving who r row)) =
  if sameSupplier n who && not (sourceIsPresent who (committedSource c))
    then Just (St w c (SupplyIdle who r row)) else Nothing
stepRule _ _ = Nothing

public export
data Execution : (start : State) -> List Rule -> (end : State) -> Type where
  End : {0 end : State} -> (0 wf : wellFormed end = True) -> Execution end [] end
  Takes : {0 start, middle, end : State} -> {0 label : Rule} -> {0 rest : List Rule} ->
    (0 wf : wellFormed start = True) -> (0 enabled : stepRule label start = Just middle) ->
    Execution middle rest end -> Execution start (label :: rest) end

public export
run : List Rule -> State -> Maybe State
run [] s = if wellFormed s then Just s else Nothing
run (r :: rest) s = if wellFormed s then
  case stepRule r s of
    Nothing => Nothing
    Just middle => run rest middle
  else Nothing

0 reify : (rs : List Rule) -> (s, end : State) -> run rs s = Just end -> Execution s rs end
reify [] s end ok with (wellFormed s) proof wf
  reify [] s s Refl | True = End wf
  reify [] s end Refl | False impossible
reify (r :: rest) s end ok with (wellFormed s) proof wf
  reify (r :: rest) s end Refl | False impossible
  reify (r :: rest) s end ok | True with (stepRule r s) proof took
    reify (r :: rest) s end Refl | True | Nothing impossible
    reify (r :: rest) s end ok | True | Just middle = Takes wf took (reify rest middle end ok)

public export
orchestration : List Rule -> List Rule
orchestration [] = []
orchestration (r@(Insert _) :: rest) = r :: orchestration rest
orchestration (r@(Retire _) :: rest) = r :: orchestration rest
orchestration (r@(Remove _) :: rest) = r :: orchestration rest
orchestration (_ :: rest) = orchestration rest

births : List Rule -> List Owner
births [] = []
births (Insert n :: rest) = n :: births rest
births (_ :: rest) = births rest

-- The only possible precedence edges go from a service supplier's
-- provision to the consumer's declaration. No parent creates an edge.
public export
data DependencyEdge : Owner -> Owner -> Type where
  ServiceEdge : {0 provider : Supplier} -> DependencyEdge (Supply provider) Consumer

public export
data DependencyPath : Owner -> Owner -> Type where
  One : {0 a, b : Owner} -> DependencyEdge a b -> DependencyPath a b
  More : {0 a, b, c : Owner} -> DependencyEdge a b -> DependencyPath b c -> DependencyPath a c

0 fromConsumer : {0 n : Owner} -> DependencyPath Consumer n -> Void
fromConsumer (One ServiceEdge) impossible
fromConsumer (More ServiceEdge _) impossible

0 acyclic : (n : Owner) -> DependencyPath n n -> Void
acyclic Consumer loop = fromConsumer loop
acyclic (Supply s) (One ServiceEdge) impossible
acyclic (Supply s) (More ServiceEdge rest) = fromConsumer rest

clientPresent : ClientFiber -> Bool
clientPresent NoClient = False
clientPresent _ = True

supportedSupplier : Supplier -> SupplyFiber -> Bool
supportedSupplier n NoSupply = False
supportedSupplier n (SupplyIdle m r _) = sameSupplier n m && not r
supportedSupplier n (SupplyLoading m r _) = sameSupplier n m && not r
supportedSupplier n (SupplyActive m r) = sameSupplier n m && not r
supportedSupplier n (SupplyLeaving m r _) = sameSupplier n m && not r

public export
supportAt : State -> Owner -> Bool
supportAt (St _ c p) Consumer = clientPresent c && (supportedSupplier Old p || supportedSupplier New p)
supportAt (St _ _ p) (Supply n) = supportedSupplier n p

public export
0 provisionTotal : (s : State) ->
  ((view : Supplier) -> (x : Bool) -> client s = ClientActive view x -> rowAt s Consumer = [(Result, x)],
   (name : Supplier) -> (r : Bool) -> supplier s = SupplyActive name r -> rowAt s (Supply name) = [(Service, False)])
provisionTotal (St () c p) = (\view, x, active => rewrite active in Refl, supplyTotal p)
  where
    0 supplyTotal : (p : SupplyFiber) -> (n : Supplier) -> (r : Bool) -> p = SupplyActive n r ->
      rowAt (St () c p) (Supply n) = [(Service, False)]
    supplyTotal .(SupplyActive Old r) Old r Refl = Refl
    supplyTotal .(SupplyActive New r) New r Refl = Refl

public export
withFirstEpisode : List Rule
withFirstEpisode = [Insert Consumer, Insert (Supply Old), Begin (Supply Old), Finish (Supply Old),
  Begin Consumer, Finish Consumer, Retire Old, Leave (Supply Old), Leave Consumer,
  Unload Consumer, Unload (Supply Old), Remove Old, Insert (Supply New),
  Begin (Supply New), Finish (Supply New), Begin Consumer, Finish Consumer]

public export
withoutFirstEpisode : List Rule
withoutFirstEpisode = [Insert Consumer, Insert (Supply Old), Retire Old, Remove Old, Insert (Supply New),
  Begin (Supply New), Finish (Supply New), Begin Consumer, Finish Consumer]

public export
withEnd, withoutEnd : State
withEnd = St () (ClientActive New True) (SupplyActive New False)
withoutEnd = St () (ClientActive New False) (SupplyActive New False)

export
0 firstExecution : Execution initial withFirstEpisode withEnd
firstExecution = reify withFirstEpisode initial withEnd Refl

export
0 secondExecution : Execution initial withoutFirstEpisode withoutEnd
secondExecution = reify withoutFirstEpisode initial withoutEnd Refl

public export
TraceBirth : List Rule -> Owner -> Unit -> Type
TraceBirth rs n () = Elem n (births rs)

public export
ApproxBy : (Owner -> Owner) -> State -> State -> Type
ApproxBy move left right =
  (ambient left = ambient right, (n : Owner) -> rowAt left n = rowAt right (move n))

0 noApprox : (move : Owner -> Owner) -> ApproxBy move withEnd withoutEnd -> Void
noApprox move (_, tables) = distinguish (move Consumer) (tables Consumer)
  where
    0 distinguish : (target : Owner) -> [(Result, True)] = rowAt withoutEnd target -> Void
    distinguish Consumer Refl impossible
    distinguish (Supply Old) Refl impossible
    distinguish (Supply New) Refl impossible

public export
record PrintedPremises (rs : List Rule) (end : State) where
  constructor MeetsPrintedPremises
  0 reached : Execution initial rs end
  0 quietEnd : quiescent end = True
  0 noPrecedenceCycle : (n : Owner) -> DependencyPath n n -> Void
  0 totalProvision : (s : State) ->
    ((view : Supplier) -> (x : Bool) -> client s = ClientActive view x -> rowAt s Consumer = [(Result, x)],
     (name : Supplier) -> (r : Bool) -> supplier s = SupplyActive name r -> rowAt s (Supply name) = [(Service, False)])
  0 supportExactly : (supportAt end Consumer = True, supportAt end (Supply New) = True, supportAt end (Supply Old) = False)
  0 literalBirths : births rs = [Consumer, Supply Old, Supply New]
  0 independent : PrintedPairwise Owner State Unit FixtureComponent stateEquivalence EqEquivalence (TraceBirth rs) iteration

public export
record UnitTableRefutation where
  constructor ExposeDifference
  0 firstRun : PrintedPremises withFirstEpisode withEnd
  0 secondRun : PrintedPremises withoutFirstEpisode withoutEnd
  0 sameInputs : orchestration withFirstEpisode = orchestration withoutFirstEpisode
  0 equalObservations : Simeq withEnd withoutEnd
  0 noExactTables : (move : NameBijection Owner) -> Not (ApproxBy (renameForward move) withEnd withoutEnd)

export
0 def60UnitTheoremCounterexample : UnitTableRefutation
def60UnitTheoremCounterexample = ExposeDifference
  (MeetsPrintedPremises firstExecution Refl acyclic provisionTotal (Refl, Refl, Refl) Refl pairwise)
  (MeetsPrintedPremises secondExecution Refl acyclic provisionTotal (Refl, Refl, Refl) Refl pairwise)
  Refl (Refl, Refl) (\move => noApprox (renameForward move))

||| The exact-effects consequence of printed Theorem 73(2) on this
||| Unit carrier (forget its additional observational conclusion).
public export
0 PrintedUnitPart2Exact : Type
PrintedUnitPart2Exact = {leftWord, rightWord : List Rule} -> {left, right : State} ->
  PrintedPremises leftWord left -> PrintedPremises rightWord right ->
  orchestration leftWord = orchestration rightWord ->
  (chi : NameBijection Owner ** ApproxBy (renameForward chi) left right)

export
0 refutePrintedUnitPart2 : PrintedUnitPart2Exact -> Void
refutePrintedUnitPart2 theorem =
  let counter = def60UnitTheoremCounterexample in
  case theorem (firstRun counter) (secondRun counter) (sameInputs counter) of
    (chi ** exact) => noExactTables counter chi exact

-- Neither native exact recovery nor an exact local witness with the
-- observed identity inverse can interpret this first consumer iteration.
export
0 firstFinishNotExactlyRecovered :
  Not (rowAt (forward Consumer (St () (ClientLoading Old Nothing) (SupplyActive Old False))) Consumer =
    rowAt (St () (ClientLoading Old Nothing) (SupplyActive Old False)) Consumer)
firstFinishNotExactlyRecovered Refl impossible

||| Forget the terminal continuation, not any field of Gamma. This is the
||| total Def. 8 effect function underlying the actual singleton iterator.
public export
callback : Owner -> EffFn State
callback n s = (CP5Def60UnitPaperRules.forward n s, id)

||| Both the forward and the total inverse are exactly those returned by
||| the callback used at Finish; the continuation and registration are absent.
export
0 callbackReadback : (n : Owner) -> (s : State) ->
  iteration n () s = Just (MkPrintedYield (fst (callback n s))
    (\probe => Just (snd (callback n s) probe)) Nothing Nothing)
callbackReadback n s = Refl

||| Eq. (18) is exact equality on all of Gamma (pointwise as in Effects).
||| Eq. (19) holds in both directions: the yielded map is literally id.
export
0 callbackIndependent : (a, b : Owner) -> Not (a = b) ->
  Independent (callback a) (callback b)
callbackIndependent a b distinct = MkIndependent
  (generatorsSettleCommutation generators) (\_, _, _ => Refl) (\_, _, _ => Refl)
  where
    0 generators : GeneratorsCommute (callback a) (callback b)
    generators ForwardGenerator ForwardGenerator s = generatorsCommute a b distinct s
    generators ForwardGenerator (YieldedGenerator _) s = Refl
    generators (YieldedGenerator _) ForwardGenerator s = Refl
    generators (YieldedGenerator _) (YieldedGenerator _) s = Refl

||| Def. 19 is about EffFn, not EffStar. The actual inverse witnesses the
||| Def. 51 observation, but cannot witness Def. 8 exact recovery.
export
0 callbackRecovery : (n : Owner) -> (s : State) ->
  projection (snd (callback n s) (fst (callback n s))) = projection s
callbackRecovery n s = snd (definition51 n s s Refl)

export
0 callbackNotEffStar : Not ((s : State) -> snd (callback Consumer s) (fst (callback Consumer s)) = s)
callbackNotEffStar exact = firstFinishNotExactlyRecovered
  (cong (\s => rowAt s Consumer) (exact (St () (ClientLoading Old Nothing) (SupplyActive Old False))))

-- Stop both checked executions immediately after Remove Old.  The observer
-- sees no active keys; only the run that closed a consumer episode has a
-- Result binding in the consumer's *inactive* owned table.
public export
withOldOnly, withoutOldOnly : List Rule
withOldOnly = Data.List.take 12 withFirstEpisode
withoutOldOnly = Data.List.take 4 withoutFirstEpisode

public export
withIdleEnd, withoutIdleEnd : State
withIdleEnd = St () (ClientIdle (Just False)) NoSupply
withoutIdleEnd = St () (ClientIdle Nothing) NoSupply

export
0 exercisedOld : Execution initial withOldOnly withIdleEnd
exercisedOld = reify withOldOnly initial withIdleEnd Refl

export
0 skippedOld : Execution initial withoutOldOnly withoutIdleEnd
skippedOld = reify withoutOldOnly initial withoutIdleEnd Refl

||| Forget the payload of every owned table, even the inactive ones.
||| Quotienting each table by Def. 33's *key equivalences* implies this
||| much: related payloads can change values, but cannot create a key.
public export
TableDomainsBy : (Owner -> Owner) -> State -> State -> Type
TableDomainsBy move left right =
  (n : Owner) -> present left n = True ->
  map fst (rowAt left n) = map fst (rowAt right (move n))

export
0 noIdleTableDomains : (move : Owner -> Owner) ->
  Not (TableDomainsBy move withIdleEnd withoutIdleEnd)
noIdleTableDomains move domains = distinguish (move Consumer) (domains Consumer Refl)
  where
    0 distinguish : (target : Owner) -> [Result] = map fst (rowAt withoutIdleEnd target) -> Void
    distinguish Consumer Refl impossible
    distinguish (Supply Old) Refl impossible
    distinguish (Supply New) Refl impossible

||| The carrier represents no failures. Execution checks well-formedness
||| at each cut; the other paper hypotheses common to A' and B' are quiet,
||| acyclic precedence, and totality on provision for each activation.
public export
record PaperHealth (rs : List Rule) (end : State) where
  constructor HealthyExecution
  0 paperExecution : Execution initial rs end
  0 paperQuiet : quiescent end = True
  0 paperAcyclic : (n : Owner) -> DependencyPath n n -> Void
  0 paperTotal : (s : State) ->
    ((view : Supplier) -> (x : Bool) -> client s = ClientActive view x -> rowAt s Consumer = [(Result, x)],
     (name : Supplier) -> (r : Bool) -> supplier s = SupplyActive name r -> rowAt s (Supply name) = [(Service, False)])

public export
PrintedTraceCallbacks : List Rule -> Type
PrintedTraceCallbacks rs =
  PrintedPairwise Owner State Unit FixtureComponent stateEquivalence EqEquivalence (TraceBirth rs) iteration

public export
ExactTraceCallbacks : List Rule -> Type
ExactTraceCallbacks rs = (a, b : Owner) -> Not (a = b) ->
  TraceBirth rs a () -> TraceBirth rs b () -> Independent (callback a) (callback b)

||| All defined effects, inverses, and actual rule edits on this carrier
||| leave ambient state invariant, even when tested away from a legal cut.
export
0 ambientInert : (s, t : State) -> ambient s = ambient t
ambientInert (St () _ _) (St () _ _) = Refl

public export
record IdleTableRefutation where
  constructor StopsAfterOld
  0 withHealth : PaperHealth withOldOnly withIdleEnd
  0 withoutHealth : PaperHealth withoutOldOnly withoutIdleEnd
  0 withPrintedCallbacks : PrintedTraceCallbacks withOldOnly
  0 withoutPrintedCallbacks : PrintedTraceCallbacks withoutOldOnly
  0 withExactCallbacks : ExactTraceCallbacks withOldOnly
  0 withoutExactCallbacks : ExactTraceCallbacks withoutOldOnly
  0 sameCommands : orchestration withOldOnly = orchestration withoutOldOnly
  0 emptySupport : (n : Owner) -> supportAt withIdleEnd n = False
  0 sameObservations : Simeq withIdleEnd withoutIdleEnd
  0 differentDomains : (move : NameBijection Owner) ->
    Not (TableDomainsBy (renameForward move) withIdleEnd withoutIdleEnd)

export
0 idleTableRefutation : IdleTableRefutation
idleTableRefutation = StopsAfterOld
  (HealthyExecution exercisedOld Refl acyclic provisionTotal)
  (HealthyExecution skippedOld Refl acyclic provisionTotal)
  pairwise pairwise (\a, b, distinct, _, _ => callbackIndependent a b distinct)
  (\a, b, distinct, _, _ => callbackIndependent a b distinct)
  Refl unsupported (Refl, Refl) (\move => noIdleTableDomains (renameForward move))
  where
    0 unsupported : (n : Owner) -> supportAt withIdleEnd n = False
    unsupported Consumer = Refl
    unsupported (Supply _) = Refl

||| A consequence weaker than the paper's Part (2): keep just the owned
||| table domains at present names; drop the separate Eq. (53) conclusion.
public export
0 PaperPart2TableDomains : (List Rule -> Type) -> Type
PaperPart2TableDomains independent = {leftWord, rightWord : List Rule} -> {left, right : State} ->
  PaperHealth leftWord left -> PaperHealth rightWord right ->
  independent leftWord -> independent rightWord ->
  orchestration leftWord = orchestration rightWord ->
  (chi : NameBijection Owner ** TableDomainsBy (renameForward chi) left right)

0 refutePart2 : {0 independent : List Rule -> Type} ->
  independent withOldOnly -> independent withoutOldOnly -> PaperPart2TableDomains independent -> Void
refutePart2 leftLaw rightLaw theorem =
  case theorem (withHealth idleTableRefutation) (withoutHealth idleTableRefutation)
         leftLaw rightLaw (sameCommands idleTableRefutation) of
    (chi ** domains) => differentDomains idleTableRefutation chi domains

export
0 refuteAPrimePart2 : PaperPart2TableDomains PrintedTraceCallbacks -> Void
refuteAPrimePart2 = refutePart2 (withPrintedCallbacks idleTableRefutation) (withoutPrintedCallbacks idleTableRefutation)

export
0 refuteBPrimePart2 : PaperPart2TableDomains ExactTraceCallbacks -> Void
refuteBPrimePart2 = refutePart2 (withExactCallbacks idleTableRefutation) (withoutExactCallbacks idleTableRefutation)

0 canonicalRule : State -> Rule -> Type
canonicalRule _ (Insert _) = Unit
canonicalRule _ (Retire _) = Unit
canonicalRule _ (Remove _) = Unit
canonicalRule end (Begin n) = supportAt end n = True
canonicalRule end (Finish n) = supportAt end n = True
canonicalRule end (Leave n) = supportAt end n = True
canonicalRule end (Unload n) = supportAt end n = True

||| Use only the consequence of canonical form needed here: unsupported
||| fibers take no lifecycle step (the paragraph at paper lines 2319–2321).
||| Dropping the rest of the ordering and contiguity obligations makes the
||| claimed existence weaker, so impossibility still refutes Part (1).
public export
0 SupportedLifecycle : State -> List Rule -> Type
SupportedLifecycle end [] = Unit
SupportedLifecycle end (rule :: rest) = (canonicalRule end rule, SupportedLifecycle end rest)

0 unsupportedNotLicensed : (value : Bool) -> value = False -> value = True -> Void
unsupportedNotLicensed False Refl Refl impossible

0 onlyCommands : {0 end : State} -> ((n : Owner) -> supportAt end n = False) ->
  (rs : List Rule) -> SupportedLifecycle end rs -> rs = orchestration rs
onlyCommands empty [] _ = Refl
onlyCommands empty (Insert n :: rs) (_, tail) = cong (Insert n ::) (onlyCommands empty rs tail)
onlyCommands empty (Retire n :: rs) (_, tail) = cong (Retire n ::) (onlyCommands empty rs tail)
onlyCommands empty (Remove n :: rs) (_, tail) = cong (Remove n ::) (onlyCommands empty rs tail)
onlyCommands {end} empty (Begin n :: rs) (allowed, _) = void (unsupportedNotLicensed (supportAt end n) (empty n) allowed)
onlyCommands {end} empty (Finish n :: rs) (allowed, _) = void (unsupportedNotLicensed (supportAt end n) (empty n) allowed)
onlyCommands {end} empty (Leave n :: rs) (allowed, _) = void (unsupportedNotLicensed (supportAt end n) (empty n) allowed)
onlyCommands {end} empty (Unload n :: rs) (allowed, _) = void (unsupportedNotLicensed (supportAt end n) (empty n) allowed)

0 executionReadback : {0 start, end : State} -> {0 rs : List Rule} ->
  Execution start rs end -> run rs start = Just end
executionReadback (End wf) = rewrite wf in Refl
executionReadback (Takes wf step rest) = rewrite wf in rewrite step in executionReadback rest

0 justUnique : {0 left, right : State} -> Just left = Just right -> left = right
justUnique Refl = Refl

0 canonicalEndpoint : {0 word : List Rule} -> {0 end : State} ->
  Execution initial word end -> orchestration word = orchestration withOldOnly ->
  SupportedLifecycle withIdleEnd word -> end = withoutIdleEnd
canonicalEndpoint {word} {end} execution inputs eligible =
  let 0 only : (word = orchestration withOldOnly)
      only = trans (onlyCommands (emptySupport idleTableRefutation) word eligible) inputs
      0 readback : (run (orchestration withOldOnly) initial = Just end)
      readback = replace {p = \rs => run rs initial = Just end} only (executionReadback execution)
      0 ran : (run (orchestration withOldOnly) initial = Just withoutIdleEnd)
      ran = Refl
  in justUnique (trans (sym readback) ran)

||| A weaker Part (1) consequence: in this root-only model no iterator
||| registers a name, hence the reduction withdraws no names and must
||| preserve at least the key domains of the original retained tables.
public export
0 PaperPart1TableDomains : (List Rule -> Type) -> Type
PaperPart1TableDomains independent = {word : List Rule} -> {end : State} ->
  PaperHealth word end -> independent word ->
  (canonical : List Rule ** final : State **
    (Execution initial canonical final,
     orchestration canonical = orchestration word,
     SupportedLifecycle end canonical,
     (chi : NameBijection Owner ** TableDomainsBy (renameForward chi) end final)))

0 refutePart1 : {0 independent : List Rule -> Type} ->
  independent withOldOnly -> PaperPart1TableDomains independent -> Void
refutePart1 law theorem = case theorem (withHealth idleTableRefutation) law of
  (canonical ** final ** (reached, commands, allowed, (chi ** domains))) =>
    differentDomains idleTableRefutation chi
      (replace {p = TableDomainsBy (renameForward chi) withIdleEnd}
        (canonicalEndpoint reached commands allowed) domains)

export
0 refuteAPrimePart1 : PaperPart1TableDomains PrintedTraceCallbacks -> Void
refuteAPrimePart1 = refutePart1 (withPrintedCallbacks idleTableRefutation)

export
0 refuteBPrimePart1 : PaperPart1TableDomains ExactTraceCallbacks -> Void
refuteBPrimePart1 = refutePart1 (withExactCallbacks idleTableRefutation)
