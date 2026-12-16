module DGamma.CP5CanonicalGuardLinearization

import DGamma.Coeffects
import Data.List
import Data.List.Elem
import Data.Nat
import Data.Nat.Order.Properties
import Decidable.Equality

%default total
%unbound_implicits off

||| Vertices are occurrence IDs, not raw actor names. The priority function
||| supplies the actor's support rank; IDs break equal ranks independently of
||| whatever topological order authenticated the graph.
public export
data Prefer : (rank : Nat -> Nat) -> Nat -> Nat -> Type where
  LowerRank : {rank : Nat -> Nat} -> {x, y : Nat} -> LT (rank x) (rank y) -> Prefer rank x y
  EarlierID : {rank : Nat -> Nat} -> {x, y : Nat} -> rank x = rank y -> LTE x y -> Prefer rank x y

export
0 preferReflexive : (rank : Nat -> Nat) -> (x : Nat) -> Prefer rank x x
preferReflexive rank x = EarlierID Refl reflexive

export
0 preferTransitive : {rank : Nat -> Nat} -> {x, y, z : Nat} -> Prefer rank x y -> Prefer rank y z -> Prefer rank x z
preferTransitive (LowerRank first) (LowerRank second) = LowerRank (transitive first (lteSuccLeft second))
preferTransitive {rank} {x} (LowerRank smaller) (EarlierID equal _) =
  LowerRank (replace {p = LTE (S (rank x))} equal smaller)
preferTransitive {rank} {z} (EarlierID equal _) (LowerRank smaller) =
  LowerRank (replace {p = \r => LTE (S r) (rank z)} (sym equal) smaller)
preferTransitive (EarlierID first left) (EarlierID second right) = EarlierID (trans first second) (transitive left right)

export
0 preferUnique : {rank : Nat -> Nat} -> {x, y : Nat} -> Prefer rank x y -> Prefer rank y x -> x = y
preferUnique (LowerRank first) (LowerRank second) = void (succNotLTEpred (transitive first (lteSuccLeft second)))
preferUnique {rank} {x} (LowerRank first) (EarlierID second _) =
  void (succNotLTEpred (replace {p = LTE (S (rank x))} second first))
preferUnique {rank} {y} (EarlierID first _) (LowerRank second) =
  void (succNotLTEpred (replace {p = LTE (S (rank y))} first second))
preferUnique (EarlierID _ left) (EarlierID _ right) = antisymmetric left right

export
preferTotal : (rank : Nat -> Nat) -> (x, y : Nat) -> Either (Prefer rank x y) (Prefer rank y x)
preferTotal rank x y = case isLT (rank x) (rank y) of
  Yes first => Left (LowerRank first)
  No notFirst => case isLT (rank y) (rank x) of
    Yes second => Right (LowerRank second)
    No notSecond =>
      let same = antisymmetric (notLTImpliesGTE notSecond) (notLTImpliesGTE notFirst) in
      case isLTE x y of
        Yes ties => Left (EarlierID same ties)
        No later => Right (EarlierID (sym same) (lteSuccLeft (notLTEImpliesGT later)))

public export
ReadyIn : (edge : Nat -> Nat -> Bool) -> List Nat -> Nat -> Type
ReadyIn edge pool node = (from : Nat) -> Elem from pool -> edge from node = False

public export
record BlocksReady (edge : Nat -> Nat -> Bool) (pool : List Nat) (node : Nat) where
  constructor MkBlocksReady
  blocker : Nat
  0 blockerInPool : Elem blocker pool
  0 blockingEdge : edge blocker node = True

private
checkReady : (edge : Nat -> Nat -> Bool) -> (pool : List Nat) -> (node : Nat) ->
  Either (BlocksReady edge pool node) (ReadyIn edge pool node)
checkReady edge [] node = Right (\_, member => void (uninhabited member))
checkReady edge (head :: tail) node with (edge head node) proof observed
  checkReady edge (head :: tail) node | True = Left (MkBlocksReady head Here observed)
  checkReady edge (head :: tail) node | False = case checkReady edge tail node of
    Left (MkBlocksReady blocker present reason) => Left (MkBlocksReady blocker (There present) reason)
    Right ready => Right (extend ready)
    where
      extend : ReadyIn edge tail node -> ReadyIn edge (head :: tail) node
      extend ready _ Here = observed
      extend ready other (There next) = ready other next

public export
record BestReady (edge : Nat -> Nat -> Bool) (rank : Nat -> Nat) (pool, candidates : List Nat) where
  constructor MkBestReady
  bestID : Nat
  0 bestListed : Elem bestID candidates
  0 bestReady : ReadyIn edge pool bestID
  0 bestPreferred : (other : Nat) -> Elem other candidates -> ReadyIn edge pool other -> Prefer rank bestID other

private
NoReady : (edge : Nat -> Nat -> Bool) -> (pool, candidates : List Nat) -> Type
NoReady edge pool candidates = (other : Nat) -> Elem other candidates -> ReadyIn edge pool other -> Void

private
0 rejectBlocked : {edge : Nat -> Nat -> Bool} -> {pool : List Nat} -> {node : Nat} ->
  BlocksReady edge pool node -> ReadyIn edge pool node -> Void
rejectBlocked (MkBlocksReady blocker member blocked) yes = absurd (trans (sym blocked) (yes blocker member))

public export
data BestDecision : (edge : Nat -> Nat -> Bool) -> (rank : Nat -> Nat) -> (pool, candidates : List Nat) -> Type where
  AllBlocked : {edge : Nat -> Nat -> Bool} -> {rank : Nat -> Nat} -> {pool, candidates : List Nat} ->
    (0 none : NoReady edge pool candidates) -> BestDecision edge rank pool candidates
  SelectedBest : {edge : Nat -> Nat -> Bool} -> {rank : Nat -> Nat} -> {pool, candidates : List Nat} ->
    BestReady edge rank pool candidates -> BestDecision edge rank pool candidates

||| No dependence on source order is hidden in tie breaking. Only a genuinely
||| ready vertex can be selected, and the proof ranks it against all other
||| ready vertices in the supplied roster.
export
chooseBestReady : (edge : Nat -> Nat -> Bool) -> (rank : Nat -> Nat) -> (pool, candidates : List Nat) ->
  BestDecision edge rank pool candidates
chooseBestReady edge rank pool [] = AllBlocked (\_, member, _ => void (uninhabited member))
chooseBestReady edge rank pool (head :: tail) = addHead
  (checkReady edge pool head) (chooseBestReady edge rank pool tail)
  where
    addHead : Either (BlocksReady edge pool head) (ReadyIn edge pool head) ->
      BestDecision edge rank pool tail ->
      BestDecision edge rank pool (head :: tail)
    addHead (Left blocked) (AllBlocked noTail) = AllBlocked rejectAll
      where
        0 rejectAll : NoReady edge pool (head :: tail)
        rejectAll _ Here ready = rejectBlocked blocked ready
        rejectAll other (There next) ready = noTail other next ready
    addHead (Left blocked) (SelectedBest tailBest) = SelectedBest (MkBestReady (bestID tailBest) (There (bestListed tailBest))
      (bestReady tailBest) preferTail)
      where
        0 preferTail : (other : Nat) -> Elem other (head :: tail) -> ReadyIn edge pool other -> Prefer rank (bestID tailBest) other
        preferTail _ Here ready = void (rejectBlocked blocked ready)
        preferTail other (There next) ready = bestPreferred tailBest other next ready
    addHead (Right headReady) (AllBlocked noTail) = SelectedBest (MkBestReady head Here headReady preferHead)
      where
        0 preferHead : (other : Nat) -> Elem other (head :: tail) -> ReadyIn edge pool other -> Prefer rank head other
        preferHead _ Here _ = preferReflexive rank head
        preferHead other (There next) ready = void (noTail other next ready)
    addHead (Right headReady) (SelectedBest tailBest) = case preferTotal rank head (bestID tailBest) of
      Left first => SelectedBest (MkBestReady head Here headReady (preferHead first))
      Right second => SelectedBest (MkBestReady (bestID tailBest) (There (bestListed tailBest)) (bestReady tailBest) (preferTail second))
      where
        0 preferHead : Prefer rank head (bestID tailBest) ->
          (other : Nat) -> Elem other (head :: tail) -> ReadyIn edge pool other -> Prefer rank head other
        preferHead first _ Here _ = preferReflexive rank head
        preferHead first other (There next) ready = preferTransitive first (bestPreferred tailBest other next ready)

        0 preferTail : Prefer rank (bestID tailBest) head ->
          (other : Nat) -> Elem other (head :: tail) -> ReadyIn edge pool other -> Prefer rank (bestID tailBest) other
        preferTail second _ Here _ = second
        preferTail second other (There next) ready = bestPreferred tailBest other next ready

||| A bypassed occurrence preferred by policy is not merely delayed: there
||| is an actual remaining predecessor edge that prevents it from being picked.
export
0 bypassedHasBlocker : {edge : Nat -> Nat -> Bool} -> {rank : Nat -> Nat} -> {pool : List Nat} ->
  (picked : BestReady edge rank pool pool) -> (other : Nat) -> Elem other pool ->
  Prefer rank other (bestID picked) -> Not (other = bestID picked) -> BlocksReady edge pool other
bypassedHasBlocker {edge} {pool} picked other member preferred distinct = case checkReady edge pool other of
  Left blocker => blocker
  Right ready => void (distinct (preferUnique preferred (bestPreferred picked other member ready)))

public export
SameVertices : List Nat -> List Nat -> Type
SameVertices left right = (node : Nat) -> (Elem node left -> Elem node right, Elem node right -> Elem node left)

||| At an identical induced graph, the selected ID is a function of its
||| vertex set, not the history in which the pending vertices were found.
export
0 bestIndependentOfRosterOrder : {edge : Nat -> Nat -> Bool} -> {rank : Nat -> Nat} ->
  {left, right : List Nat} -> (first : BestReady edge rank left left) -> (second : BestReady edge rank right right) ->
  SameVertices left right -> bestID first = bestID second
bestIndependentOfRosterOrder first second same = preferUnique
  (bestPreferred first (bestID second) (snd (same (bestID second)) (bestListed second))
    (\n, member => bestReady second n (fst (same n) member)))
  (bestPreferred second (bestID first) (fst (same (bestID first)) (bestListed first))
    (\n, member => bestReady first n (snd (same n) member)))

||| The authentic source chronology is already one topological witness. In
||| particular, cycles need never be assumed away by another domain premise.
public export
data Chronology : (edge : Nat -> Nat -> Bool) -> List Nat -> Type where
  ChronologyEnd : {edge : Nat -> Nat -> Bool} -> Chronology edge []
  ChronologyStep : {edge : Nat -> Nat -> Bool} -> {first : Nat} -> {later : List Nat} ->
    (0 ready : ReadyIn edge (first :: later) first) -> Chronology edge later -> Chronology edge (first :: later)

public export
stripVertex : (selected : Nat) -> List Nat -> List Nat
stripVertex selected [] = []
stripVertex selected (head :: tail) = case decEq selected head of
  Yes _ => stripVertex selected tail
  No _ => head :: stripVertex selected tail

private
0 stripContained : (selected : Nat) -> (pool : List Nat) -> {node : Nat} ->
  Elem node (stripVertex selected pool) -> Elem node pool
stripContained selected [] member = absurd member
stripContained selected (head :: tail) member with (decEq selected head)
  stripContained selected (head :: tail) member | Yes _ = There (stripContained selected tail member)
  stripContained selected (head :: tail) Here | No _ = Here
  stripContained selected (head :: tail) (There next) | No _ = There (stripContained selected tail next)

private
0 remainingDistinct : (selected : Nat) -> (pool : List Nat) -> Not (Elem selected (stripVertex selected pool))
remainingDistinct selected [] member = absurd member
remainingDistinct selected (head :: tail) member with (decEq selected head)
  remainingDistinct selected (head :: tail) member | Yes _ = remainingDistinct selected tail member
  remainingDistinct selected (selected :: tail) Here | No distinct = distinct Refl
  remainingDistinct selected (head :: tail) (There next) | No _ = remainingDistinct selected tail next

private
0 keepOther : (selected : Nat) -> (pool : List Nat) -> {node : Nat} -> Not (selected = node) ->
  Elem node pool -> Elem node (stripVertex selected pool)
keepOther selected (node :: tail) distinct Here with (decEq selected node)
  keepOther selected (node :: tail) distinct Here | Yes same = void (distinct same)
  keepOther selected (node :: tail) distinct Here | No _ = Here
keepOther selected (head :: tail) distinct (There later) with (decEq selected head)
  keepOther selected (head :: tail) distinct (There later) | Yes _ = keepOther selected tail distinct later
  keepOther selected (head :: tail) distinct (There later) | No _ = There (keepOther selected tail distinct later)

private
0 stripSameVertices : (selected : Nat) -> (left, right : List Nat) -> SameVertices left right ->
  SameVertices (stripVertex selected left) (stripVertex selected right)
stripSameVertices selected left right same node = (\member => keepOther selected right (distinct left member)
  (fst (same node) (stripContained selected left member)),
  \member => keepOther selected left (distinct right member) (snd (same node) (stripContained selected right member)))
  where
    0 distinct : (pool : List Nat) -> Elem node (stripVertex selected pool) -> Not (selected = node)
    distinct pool member equal = remainingDistinct selected pool (replace {p = \x => Elem x (stripVertex selected pool)} (sym equal) member)

private
0 stripChronology : {edge : Nat -> Nat -> Bool} -> (selected : Nat) -> (pool : List Nat) ->
  Chronology edge pool -> Chronology edge (stripVertex selected pool)
stripChronology selected [] ChronologyEnd = ChronologyEnd
stripChronology selected (head :: tail) (ChronologyStep ready later) with (decEq selected head)
  stripChronology selected (head :: tail) (ChronologyStep ready later) | Yes _ = stripChronology selected tail later
  stripChronology selected (head :: tail) (ChronologyStep ready later) | No _ = ChronologyStep
    (\node, member => ready node (keepEarlier member)) (stripChronology selected tail later)
    where
      0 keepEarlier : {node : Nat} -> Elem node (head :: stripVertex selected tail) -> Elem node (head :: tail)
      keepEarlier Here = Here
      keepEarlier (There next) = There (stripContained selected tail next)

private
0 stripAtMost : (selected : Nat) -> (pool : List Nat) -> LTE (length (stripVertex selected pool)) (length pool)
stripAtMost selected [] = LTEZero
stripAtMost selected (head :: tail) with (decEq selected head)
  stripAtMost selected (head :: tail) | Yes _ = lteSuccRight (stripAtMost selected tail)
  stripAtMost selected (head :: tail) | No _ = LTESucc (stripAtMost selected tail)

private
0 stripDecreases : (selected : Nat) -> (pool : List Nat) -> Elem selected pool ->
  LTE (S (length (stripVertex selected pool))) (length pool)
stripDecreases selected (head :: tail) here with (decEq selected head)
  stripDecreases selected (head :: tail) here | Yes _ = LTESucc (stripAtMost selected tail)
  stripDecreases selected (selected :: tail) Here | No reject = void (reject Refl)
  stripDecreases selected (head :: tail) (There later) | No _ = LTESucc (stripDecreases selected tail later)

public export
data PriorityOrder : (edge : Nat -> Nat -> Bool) -> (rank : Nat -> Nat) -> List Nat -> List Nat -> Type where
  PriorityEnd : {edge : Nat -> Nat -> Bool} -> {rank : Nat -> Nat} -> PriorityOrder edge rank [] []
  PriorityStep : {edge : Nat -> Nat -> Bool} -> {rank : Nat -> Nat} -> {pool, tail : List Nat} ->
    (chosen : BestReady edge rank pool pool) ->
    PriorityOrder edge rank (stripVertex (bestID chosen) pool) tail ->
    PriorityOrder edge rank pool (bestID chosen :: tail)

private
0 noHeadBlocked : {edge : Nat -> Nat -> Bool} -> {first : Nat} -> {later : List Nat} ->
  Chronology edge (first :: later) -> NoReady edge (first :: later) (first :: later) -> Void
noHeadBlocked (ChronologyStep ready _) none = none _ Here ready

private
linearizeBudget : (edge : Nat -> Nat -> Bool) -> (rank : Nat -> Nat) -> (fuel : Nat) -> (pool : List Nat) ->
  (0 enough : LTE (length pool) fuel) -> (0 topo : Chronology edge pool) ->
  (order : List Nat ** PriorityOrder edge rank pool order)
linearizeBudget edge rank fuel [] _ _ = ([] ** PriorityEnd)
linearizeBudget edge rank Z (head :: tail) enough _ = void (succNotLTEzero enough)
linearizeBudget edge rank (S fuel) (head :: tail) enough topo = case chooseBestReady edge rank (head :: tail) (head :: tail) of
  AllBlocked none => void (noHeadBlocked topo none)
  SelectedBest pick => case linearizeBudget edge rank fuel (stripVertex (bestID pick) (head :: tail))
    (fromLteSucc (transitive (stripDecreases (bestID pick) (head :: tail) (bestListed pick)) enough))
    (stripChronology (bestID pick) (head :: tail) topo) of
      (order ** ready) => (bestID pick :: order ** PriorityStep pick ready)

||| Kahn selection bounded by the initial roster size. The source chronology
||| supplies existence, not a tie break; any worse-priority choice retained
||| by this algorithm has a concrete blocker via `bypassedHasBlocker`.
export
guardPriorityLinearization : (edge : Nat -> Nat -> Bool) -> (rank : Nat -> Nat) -> (pool : List Nat) ->
  (0 topo : Chronology edge pool) -> (order : List Nat ** PriorityOrder edge rank pool order)
guardPriorityLinearization edge rank pool topo = linearizeBudget edge rank (length pool) pool reflexive topo

export
0 priorityNormalFormUnique : {edge : Nat -> Nat -> Bool} -> {rank : Nat -> Nat} ->
  {left, right, orderL, orderR : List Nat} ->
  PriorityOrder edge rank left orderL -> PriorityOrder edge rank right orderR ->
  SameVertices left right -> orderL = orderR
priorityNormalFormUnique PriorityEnd PriorityEnd same = Refl
priorityNormalFormUnique PriorityEnd (PriorityStep pick _) same =
  void (uninhabited (snd (same (bestID pick)) (bestListed pick)))
priorityNormalFormUnique (PriorityStep pick _) PriorityEnd same =
  void (uninhabited (fst (same (bestID pick)) (bestListed pick)))
priorityNormalFormUnique {edge} {rank} {left} {right} (PriorityStep {tail = tailL} pickL laterL)
  (PriorityStep {tail = tailR} pickR laterR) same =
    let 0 first = bestIndependentOfRosterOrder pickL pickR same
        0 later = priorityNormalFormUnique laterL
          (replace {p = \n => PriorityOrder edge rank (stripVertex n right) tailR} (sym first) laterR)
          (stripSameVertices (bestID pickL) left right same)
    in cong2 (::) first later

export
0 priorityRoster : {edge : Nat -> Nat -> Bool} -> {rank : Nat -> Nat} ->
  {pool, order : List Nat} -> PriorityOrder edge rank pool order -> SameVertices pool order
priorityRoster PriorityEnd _ = (id, id)
priorityRoster {pool} (PriorityStep {tail = rest} pick later) node = (forward (decEq (bestID pick) node), back node)
  where
    0 forward : Dec (bestID pick = node) -> Elem node pool -> Elem node (bestID pick :: rest)
    forward (Yes equal) _ = replace {p = \n => Elem n (bestID pick :: rest)} equal Here
    forward (No distinct) member = There (fst (priorityRoster later node) (keepOther (bestID pick) pool distinct member))

    0 back : (n : Nat) -> Elem n (bestID pick :: rest) -> Elem n pool
    back _ Here = bestListed pick
    back n (There next) = stripContained (bestID pick) pool (snd (priorityRoster later n) next)

export
0 priorityIsChronology : {edge : Nat -> Nat -> Bool} -> {rank : Nat -> Nat} -> {pool, order : List Nat} ->
  PriorityOrder edge rank pool order -> Chronology edge order
priorityIsChronology PriorityEnd = ChronologyEnd
priorityIsChronology {pool} (PriorityStep {tail = rest} pick later) = ChronologyStep ready (priorityIsChronology later)
  where
    0 ready : ReadyIn edge (bestID pick :: rest) (bestID pick)
    ready _ Here = bestReady pick (bestID pick) (bestListed pick)
    ready node (There next) = bestReady pick node
      (stripContained (bestID pick) pool (snd (priorityRoster later node) next))

||| A constructive path through graph linearizations. Each local crossing
||| has checked evidence that neither required directed edge exists; the
||| path is not a claim that arbitrary permutations have native diamonds.
public export
data GuardRoute : (edge : Nat -> Nat -> Bool) -> List Nat -> List Nat -> Type where
  GuardRouteEnd : {edge : Nat -> Nat -> Bool} -> {xs : List Nat} -> GuardRoute edge xs xs
  GuardRouteUnder : {edge : Nat -> Nat -> Bool} -> {head : Nat} -> {xs, ys : List Nat} ->
    GuardRoute edge xs ys -> GuardRoute edge (head :: xs) (head :: ys)
  GuardRouteAcross : {edge : Nat -> Nat -> Bool} -> {left, right : Nat} -> {tail : List Nat} ->
    (0 absentForward : edge left right = False) -> (0 absentBackward : edge right left = False) ->
    GuardRoute edge (left :: right :: tail) (right :: left :: tail)
  GuardRouteThen : {edge : Nat -> Nat -> Bool} -> {xs, ys, zs : List Nat} ->
    GuardRoute edge xs ys -> GuardRoute edge ys zs -> GuardRoute edge xs zs

private
0 stripMissing : (selected : Nat) -> (pool : List Nat) -> Not (Elem selected pool) -> stripVertex selected pool = pool
stripMissing selected [] absent = Refl
stripMissing selected (head :: tail) absent with (decEq selected head)
  stripMissing selected (selected :: tail) absent | Yes Refl = void (absent Here)
  stripMissing selected (head :: tail) absent | No _ = cong (head ::) (stripMissing selected tail (absent . There))

private
0 stripUnique : (selected : Nat) -> (pool : List Nat) -> UniqueKeys pool -> UniqueKeys (stripVertex selected pool)
stripUnique selected [] UniqueNil = UniqueNil
stripUnique selected (head :: tail) (UniqueCons fresh later) with (decEq selected head)
  stripUnique selected (head :: tail) (UniqueCons fresh later) | Yes _ = stripUnique selected tail later
  stripUnique selected (head :: tail) (UniqueCons fresh later) | No _ =
    UniqueCons (\member => fresh (stripContained selected tail member)) (stripUnique selected tail later)

private
0 remainingTail : {selected, head : Nat} -> {tail : List Nat} -> Not (selected = head) -> Elem selected (head :: tail) -> Elem selected tail
remainingTail reject Here = void (reject Refl)
remainingTail reject (There member) = member

private
0 pullReady : (edge : Nat -> Nat -> Bool) -> (selected : Nat) -> (pool : List Nat) ->
  UniqueKeys pool -> Chronology edge pool -> Elem selected pool -> ReadyIn edge pool selected ->
  GuardRoute edge pool (selected :: stripVertex selected pool)
pullReady edge selected (head :: tail) (UniqueCons fresh unique) (ChronologyStep headReady topo) member ready
  with (decEq selected head)
  pullReady edge selected (selected :: tail) (UniqueCons fresh unique) (ChronologyStep headReady topo) member ready | Yes Refl =
    replace {p = \xs => GuardRoute edge (selected :: tail) (selected :: xs)}
      (sym (stripMissing selected tail fresh)) GuardRouteEnd
  pullReady edge selected (head :: tail) (UniqueCons fresh unique) (ChronologyStep headReady topo) member ready | No distinct =
    GuardRouteThen (GuardRouteUnder (pullReady edge selected tail unique topo (remainingTail distinct member)
      (\node, seen => ready node (There seen))))
      (GuardRouteAcross (ready head Here) (headReady selected member))

||| The list-level normalization is reached by adjacent exchanges and never
||| crosses an edge of the scope/release graph. A native realization must
||| still justify and replay each exchange at its actual reached cut.
export
0 priorityRoute : {rank : Nat -> Nat} -> {order : List Nat} ->
  (edge : Nat -> Nat -> Bool) -> (pool : List Nat) ->
  UniqueKeys pool -> Chronology edge pool -> PriorityOrder edge rank pool order -> GuardRoute edge pool order
priorityRoute edge [] UniqueNil ChronologyEnd PriorityEnd = GuardRouteEnd
priorityRoute edge pool unique topo (PriorityStep pick later) = GuardRouteThen
  (pullReady edge (bestID pick) pool unique topo (bestListed pick) (bestReady pick))
  (GuardRouteUnder (priorityRoute edge (stripVertex (bestID pick) pool)
    (stripUnique (bestID pick) pool unique) (stripChronology (bestID pick) pool topo) later))

||| A candidate may choose a new reuse orientation. Only input-determined
||| scope/order edges are supplied here; native guards recheck effective key
||| availability in the chosen orientation separately.
export
0 checkChronology : (edge : Nat -> Nat -> Bool) -> (word : List Nat) -> Maybe (Chronology edge word)
checkChronology edge [] = Just ChronologyEnd
checkChronology edge (head :: tail) = case checkReady edge (head :: tail) head of
  Left _ => Nothing
  Right ready => case checkChronology edge tail of
    Nothing => Nothing
    Just later => Just (ChronologyStep ready later)

||| The admitted native source order is not discarded by the chronology test.
export
0 checkChronologyAccepts : {edge : Nat -> Nat -> Bool} -> {word : List Nat} ->
  Chronology edge word -> (accepted : Chronology edge word ** checkChronology edge word = Just accepted)
checkChronologyAccepts ChronologyEnd = (ChronologyEnd ** Refl)
checkChronologyAccepts {edge} (ChronologyStep {first} {later} ready tail) =
  finish (checkReady edge (first :: later) first) Refl (checkChronologyAccepts tail)
  where
    0 finish : (seen : Either (BlocksReady edge (first :: later) first) (ReadyIn edge (first :: later) first)) ->
      checkReady edge (first :: later) first = seen ->
      (accepted : Chronology edge later ** checkChronology edge later = Just accepted) ->
      (accepted : Chronology edge (first :: later) ** checkChronology edge (first :: later) = Just accepted)
    finish (Left blocked) _ _ = void (absurd (trans (sym (ready (blocker blocked) (blockerInPool blocked))) (blockingEdge blocked)))
    finish (Right actual) seen (accepted ** exact) = (ChronologyStep actual accepted ** (rewrite seen in rewrite exact in Refl))
