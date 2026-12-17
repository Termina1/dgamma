module DGamma.CP5Def60UnitPaperRules

import DGamma.Core
import DGamma.Coeffects
import DGamma.Effects
import DGamma.Unified
import DGamma.CP5PrintedDef60

%default total
%unbound_implicits off

-- A finite instance of the *printed* rules. In particular its iterator
-- inverses are witnessed modulo Def. 33 (Def. 51, equation 47), not by
-- the native StepEffect's stronger exact local restoration equation.

public export
data Supplier = Old | New

public export
data Owner = Consumer | Supply Supplier

public export
data Key = Result | Service

public export
data FixtureComponent = ConsumerCode | SupplyCode

public export
componentOf : Owner -> FixtureComponent
componentOf Consumer = ConsumerCode
componentOf (Supply _) = SupplyCode

public export
sameSupplier : Supplier -> Supplier -> Bool
sameSupplier Old Old = True
sameSupplier New New = True
sameSupplier _ _ = False

-- Root parents, literal declarations and the one-instruction programs are
-- fixed by owner. No component registers, and no component can raise.
-- Both suppliers have no dependencies and provide {Service}; the common
-- slot enforces disjointness. The consumer declares {Service} and provides
-- {Result}.
public export
data ClientFiber = NoClient | ClientIdle (Maybe Bool)
  | ClientLoading Supplier (Maybe Bool) | ClientActive Supplier Bool
  | ClientLeaving Supplier (Maybe Bool)

public export
data SupplyFiber = NoSupply | SupplyIdle Supplier Bool Bool
  | SupplyLoading Supplier Bool Bool | SupplyActive Supplier Bool
  | SupplyLeaving Supplier Bool Bool

-- A supplier's first flag is retirement; its second (where present) is
-- table presence. At either Active constructor provision totality is built
-- in. All Def. 51/60 probes below quantify over this entire carrier.
public export
record State where
  constructor St
  ambient : Unit
  client : ClientFiber
  supplier : SupplyFiber

public export
initial : State
initial = St () NoClient NoSupply

public export
clientRow : ClientFiber -> Maybe Bool
clientRow NoClient = Nothing
clientRow (ClientIdle x) = x
clientRow (ClientLoading _ x) = x
clientRow (ClientActive _ x) = Just x
clientRow (ClientLeaving _ x) = x

public export
supplierRow : Supplier -> SupplyFiber -> Bool
supplierRow who NoSupply = False
supplierRow who (SupplyIdle n _ x) = sameSupplier who n && x
supplierRow who (SupplyLoading n _ x) = sameSupplier who n && x
supplierRow who (SupplyActive n _) = sameSupplier who n
supplierRow who (SupplyLeaving n _ x) = sameSupplier who n && x

public export
clientBindings : Maybe Bool -> List (Key, Bool)
clientBindings Nothing = []
clientBindings (Just x) = [(Result, x)]

public export
supplyBindings : Bool -> List (Key, Bool)
supplyBindings False = []
supplyBindings True = [(Service, False)]

public export
rowAt : State -> Owner -> List (Key, Bool)
rowAt s Consumer = clientBindings (clientRow (client s))
rowAt s (Supply n) = supplyBindings (supplierRow n (supplier s))

-- The exact Result payload is a representation bit with no public test;
-- its key equivalence relates both bits. Def. 33 still sees key presence.
public export
visibleResult : ClientFiber -> Bool
visibleResult (ClientActive _ _) = True
visibleResult _ = False

public export
visibleService : SupplyFiber -> Bool
visibleService (SupplyActive _ _) = True
visibleService _ = False

public export
projection : State -> (Bool, Bool)
projection (St _ c p) = (visibleResult c, visibleService p)

public export
data Phase = Absent | Idle | Loading | Active | Leaving

public export
clientControl : ClientFiber -> (Phase, Maybe Supplier)
clientControl NoClient = (Absent, Nothing)
clientControl (ClientIdle _) = (Idle, Nothing)
clientControl (ClientLoading n _) = (Loading, Just n)
clientControl (ClientActive n _) = (Active, Just n)
clientControl (ClientLeaving n _) = (Leaving, Just n)

public export
supplyControl : SupplyFiber -> (Phase, Maybe Supplier, Bool)
supplyControl NoSupply = (Absent, Nothing, False)
supplyControl (SupplyIdle n retired _) = (Idle, Just n, retired)
supplyControl (SupplyLoading n retired _) = (Loading, Just n, retired)
supplyControl (SupplyActive n retired) = (Active, Just n, retired)
supplyControl (SupplyLeaving n retired _) = (Leaving, Just n, retired)

-- The domain, phase/cursor, retired flag, and committed supplier are the
-- only varying controls. All accumulators are identity and all parents
-- are root; the components and their declarations are fixed as above.
public export
controls : State -> ((Phase, Maybe Supplier), (Phase, Maybe Supplier, Bool))
controls (St _ c p) = (clientControl c, supplyControl p)

public export
Simeq : State -> State -> Type
Simeq x y = (projection x = projection y, controls x = controls y)

public export
stateEquivalence : Equivalence State
stateEquivalence = MkEquivalence Simeq (\_ => (Refl, Refl))
  (\(a, b) => (sym a, sym b)) (\(a, b), (c, d) => (trans a c, trans b d))

public export
nextBit : Maybe Bool -> Bool
nextBit Nothing = False
nextBit (Just b) = not b

public export
writeClient : ClientFiber -> ClientFiber
writeClient NoClient = NoClient
writeClient (ClientIdle x) = ClientIdle (Just (nextBit x))
writeClient (ClientLoading n x) = ClientLoading n (Just (nextBit x))
writeClient (ClientActive n x) = ClientActive n (not x)
writeClient (ClientLeaving n x) = ClientLeaving n (Just (nextBit x))

public export
writeSupply : Supplier -> SupplyFiber -> SupplyFiber
writeSupply who NoSupply = NoSupply
writeSupply who (SupplyIdle n r x) = SupplyIdle n r (sameSupplier who n || x)
writeSupply who (SupplyLoading n r x) = SupplyLoading n r (sameSupplier who n || x)
writeSupply who (SupplyActive n r) = SupplyActive n r
writeSupply who (SupplyLeaving n r x) = SupplyLeaving n r (sameSupplier who n || x)

public export
forward : Owner -> State -> State
forward Consumer (St w c p) = St w (writeClient c) p
forward (Supply who) (St w c p) = St w c (writeSupply who p)

export
0 forwardSimeq : (n : Owner) -> (s : State) -> Simeq (forward n s) s
forwardSimeq Consumer (St _ NoClient _) = (Refl, Refl)
forwardSimeq Consumer (St _ (ClientIdle _) _) = (Refl, Refl)
forwardSimeq Consumer (St _ (ClientLoading _ _) _) = (Refl, Refl)
forwardSimeq Consumer (St _ (ClientActive _ _) _) = (Refl, Refl)
forwardSimeq Consumer (St _ (ClientLeaving _ _) _) = (Refl, Refl)
forwardSimeq (Supply _) (St _ _ NoSupply) = (Refl, Refl)
forwardSimeq (Supply _) (St _ _ (SupplyIdle _ _ _)) = (Refl, Refl)
forwardSimeq (Supply _) (St _ _ (SupplyLoading _ _ _)) = (Refl, Refl)
forwardSimeq (Supply _) (St _ _ (SupplyActive _ _)) = (Refl, Refl)
forwardSimeq (Supply _) (St _ _ (SupplyLeaving _ _ _)) = (Refl, Refl)

public export
clientExists : ClientFiber -> Bool
clientExists NoClient = False
clientExists _ = True

public export
supplyExists : Supplier -> SupplyFiber -> Bool
supplyExists n NoSupply = False
supplyExists n (SupplyIdle actual _ _) = sameSupplier n actual
supplyExists n (SupplyLoading actual _ _) = sameSupplier n actual
supplyExists n (SupplyActive actual _) = sameSupplier n actual
supplyExists n (SupplyLeaving actual _ _) = sameSupplier n actual

public export
present : State -> Owner -> Bool
present s Consumer = clientExists (client s)
present s (Supply n) = supplyExists n (supplier s)

public export
ownInput : State -> Owner -> Maybe Bool
ownInput s Consumer = clientRow (client s)
ownInput s (Supply n) = if supplierRow n (supplier s) then Just False else Nothing

public export
rowUpdate : Owner -> Maybe Bool -> List (Key, Bool)
rowUpdate Consumer x = [(Result, nextBit x)]
rowUpdate (Supply _) _ = [(Service, False)]

0 keptSupplyRow : (a, b : Supplier) -> Not (a = b) -> (p : SupplyFiber) ->
  supplierRow b (writeSupply a p) = supplierRow b p
keptSupplyRow Old Old diff _ = void (diff Refl)
keptSupplyRow New New diff _ = void (diff Refl)
keptSupplyRow Old New _ NoSupply = Refl
keptSupplyRow Old New _ (SupplyIdle Old _ _) = Refl
keptSupplyRow Old New _ (SupplyIdle New _ _) = Refl
keptSupplyRow Old New _ (SupplyLoading Old _ _) = Refl
keptSupplyRow Old New _ (SupplyLoading New _ _) = Refl
keptSupplyRow Old New _ (SupplyActive _ _) = Refl
keptSupplyRow Old New _ (SupplyLeaving Old _ _) = Refl
keptSupplyRow Old New _ (SupplyLeaving New _ _) = Refl
keptSupplyRow New Old _ NoSupply = Refl
keptSupplyRow New Old _ (SupplyIdle Old _ _) = Refl
keptSupplyRow New Old _ (SupplyIdle New _ _) = Refl
keptSupplyRow New Old _ (SupplyLoading Old _ _) = Refl
keptSupplyRow New Old _ (SupplyLoading New _ _) = Refl
keptSupplyRow New Old _ (SupplyActive _ _) = Refl
keptSupplyRow New Old _ (SupplyLeaving Old _ _) = Refl
keptSupplyRow New Old _ (SupplyLeaving New _ _) = Refl

0 otherRow : (n, m : Owner) -> Not (n = m) -> (s : State) ->
  rowAt (forward n s) m = rowAt s m
otherRow Consumer Consumer diff _ = void (diff Refl)
otherRow Consumer (Supply _) _ (St _ _ _) = Refl
otherRow (Supply _) Consumer _ (St _ _ _) = Refl
otherRow (Supply a) (Supply b) diff (St w c p) =
  rewrite keptSupplyRow a b (\same => diff (cong Supply same)) p in Refl

0 updatedRow : (n : Owner) -> (s : State) -> present s n = True ->
  rowAt (forward n s) n = rowUpdate n (ownInput s n)
updatedRow Consumer (St _ NoClient _) Refl impossible
updatedRow Consumer (St _ (ClientIdle _) _) _ = Refl
updatedRow Consumer (St _ (ClientLoading _ _) _) _ = Refl
updatedRow Consumer (St _ (ClientActive _ _) _) _ = Refl
updatedRow Consumer (St _ (ClientLeaving _ _) _) _ = Refl
updatedRow (Supply n) (St _ _ NoSupply) Refl impossible
updatedRow (Supply n) (St _ _ (SupplyIdle m r x)) found = rewrite found in Refl
updatedRow (Supply n) (St _ _ (SupplyLoading m r x)) found = rewrite found in Refl
updatedRow (Supply n) (St _ _ (SupplyActive m r)) found = rewrite found in Refl
updatedRow (Supply n) (St _ _ (SupplyLeaving m r x)) found = rewrite found in Refl

||| Def. 48: the state map preserves all controls and foreign rows and
||| computes the owned update from its own input row alone. The declared
||| capabilities (including the consumer's Service) are not read at all.
||| The inverse, partialIdentity below, has the same confinement trivially.
export
0 forwardConfined : (n : Owner) -> (s : State) -> present s n = True ->
  (ambient (forward n s) = ambient s, controls (forward n s) = controls s,
   (m : Owner) -> Not (n = m) -> rowAt (forward n s) m = rowAt s m,
   rowAt (forward n s) n = rowUpdate n (ownInput s n))
forwardConfined Consumer s@(St _ _ _) live =
  (Refl, snd (forwardSimeq Consumer s), \m, diff => otherRow Consumer m diff s, updatedRow Consumer s live)
forwardConfined (Supply n) s@(St _ _ _) live =
  (Refl, snd (forwardSimeq (Supply n) s), \m, diff => otherRow (Supply n) m diff s, updatedRow (Supply n) s live)

public export
iteration : Owner -> Unit -> State -> Maybe (PrintedYield State Unit FixtureComponent)
iteration n () s = Just (MkPrintedYield (forward n s) partialIdentity Nothing Nothing)

-- Def. 33, without assuming agreement of controls, suffices here for
-- both iterator congruence and the recovery witness. The same terminal
-- inverse is yielded at all origins, so it is congruent even exactly.
export
0 definition51 : (n : Owner) -> (x, y : State) -> projection x = projection y ->
  (projection (forward n x) = projection (forward n y),
   projection (forward n x) = projection x)
definition51 n x y related =
  (trans (fst (forwardSimeq n x)) (trans related (sym (fst (forwardSimeq n y)))),
   fst (forwardSimeq n x))

||| The record used by Def. 60 and the lifecycle checker really yields
||| the state map, the identity recovery, and a terminal continuation.
export
0 iterationWitness : (n : Owner) -> (s : State) ->
  (result : PrintedYield State Unit FixtureComponent **
    (iteration n () s = Just result,
     yieldedState result = forward n s,
     yieldedNext result = Nothing, yieldedRegistration result = Nothing,
     (probe : State) -> yieldedInverse result probe = Just probe,
     projection (yieldedState result) = projection s))
iterationWitness n s = (MkPrintedYield (forward n s) partialIdentity Nothing Nothing **
  (Refl, Refl, Refl, Refl, \_ => Refl, fst (forwardSimeq n s)))

0 oldNew : (p : SupplyFiber) -> writeSupply Old (writeSupply New p) = writeSupply New (writeSupply Old p)
oldNew NoSupply = Refl
oldNew (SupplyIdle Old r x) = Refl
oldNew (SupplyIdle New r x) = Refl
oldNew (SupplyLoading Old r x) = Refl
oldNew (SupplyLoading New r x) = Refl
oldNew (SupplyActive _ r) = Refl
oldNew (SupplyLeaving Old r x) = Refl
oldNew (SupplyLeaving New r x) = Refl

0 commuteSupply : (a, b : Supplier) -> Not (a = b) -> (p : SupplyFiber) ->
  writeSupply a (writeSupply b p) = writeSupply b (writeSupply a p)
commuteSupply Old Old diff _ = void (diff Refl)
commuteSupply New New diff _ = void (diff Refl)
commuteSupply Old New _ p = oldNew p
commuteSupply New Old _ p = sym (oldNew p)

export
0 generatorsCommute : (a, b : Owner) -> Not (a = b) -> (s : State) ->
  forward a (forward b s) = forward b (forward a s)
generatorsCommute Consumer Consumer diff _ = void (diff Refl)
generatorsCommute Consumer (Supply _) _ (St _ _ _) = Refl
generatorsCommute (Supply _) Consumer _ (St _ _ _) = Refl
generatorsCommute (Supply a) (Supply b) diff (St w c p) =
  cong (St w c) (commuteSupply a b (\prf => diff (cong Supply prf)) p)

public export
wordMap : (n : Owner) -> {0 seed : Unit} -> PrintedMonoid (iteration n) seed -> State -> State
wordMap n PrintedIdentity x = x
wordMap n (PrintedForward () _) x = forward n x
wordMap n (PrintedInverse () _ _) x = x
wordMap n (PrintedCompose after before) x = wordMap n after (wordMap n before x)

export
0 readWord : (n : Owner) -> {0 seed : Unit} -> (word : PrintedMonoid (iteration n) seed) -> (s : State) ->
  runPrintedMonoid word s = Just (wordMap n word s)
readWord n PrintedIdentity s = Refl
readWord n (PrintedForward () _) s = Refl
readWord n (PrintedInverse () _ _) s = Refl
readWord n (PrintedCompose after before) s = rewrite readWord n before s in
  readWord n after (wordMap n before s)

0 crossOne : (a, b : Owner) -> Not (a = b) -> {0 seed : Unit} ->
  (w : PrintedMonoid (iteration b) seed) -> (s : State) ->
  forward a (wordMap b w s) = wordMap b w (forward a s)
crossOne a b diff PrintedIdentity s = Refl
crossOne a b diff (PrintedForward () _) s = generatorsCommute a b diff s
crossOne a b diff (PrintedInverse () _ _) s = Refl
crossOne a b diff (PrintedCompose after before) s =
  trans (crossOne a b diff after (wordMap b before s)) (cong (wordMap b after) (crossOne a b diff before s))

export
0 crossWords : (a, b : Owner) -> Not (a = b) -> {0 sa, sb : Unit} ->
  (left : PrintedMonoid (iteration a) sa) -> (right : PrintedMonoid (iteration b) sb) -> (s : State) ->
  wordMap a left (wordMap b right s) = wordMap b right (wordMap a left s)
crossWords a b diff PrintedIdentity right s = Refl
crossWords a b diff (PrintedForward () _) right s = crossOne a b diff right s
crossWords a b diff (PrintedInverse () _ _) right s = Refl
crossWords a b diff (PrintedCompose after before) right s =
  trans (cong (wordMap a after) (crossWords a b diff before right s))
    (crossWords a b diff after right (wordMap a before s))

export
0 pairwise : {0 births : Owner -> Unit -> Type} ->
  PrintedPairwise Owner State Unit FixtureComponent stateEquivalence EqEquivalence births iteration
pairwise = MkPrintedPairwise commute stable
  where
    0 commute : (a, b : Owner) -> Not (a = b) -> (sa, sb : Unit) -> births a sa -> births b sb ->
      (left : PrintedMonoid (iteration a) sa) -> (right : PrintedMonoid (iteration b) sb) ->
      PartialCommute stateEquivalence (runPrintedMonoid left) (runPrintedMonoid right)
    commute a b diff sa sb _ _ left right s =
      rewrite readWord b right s in rewrite readWord a left s in
      rewrite readWord a left (wordMap b right s) in rewrite readWord b right (wordMap a left s) in
      rewrite crossWords a b diff left right s in
      PartialDefined (reflexive stateEquivalence _)

    0 stable : (a, b : Owner) -> Not (a = b) -> (sa, sb, current : Unit) -> births a sa -> births b sb ->
      (0 reach : PrintedReach (iteration a) sa current) ->
      (word : PrintedMonoid (iteration b) sb) -> (s : State) ->
      PrintedStable stateEquivalence EqEquivalence (iteration a) current (runPrintedMonoid word) s
    stable a b diff sa sb () _ _ _ word s = rewrite readWord b word s in
      BothPrintedYields (\x => PartialDefined (reflexive stateEquivalence x)) BothAbsent Refl
