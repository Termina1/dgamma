module DGamma.Section3Branching

import DGamma.Core
import DGamma.Coeffects
import DGamma.Unified
import DGamma.Section3PartialAlgebra
import DGamma.Section3KeyedRespect

%default total

public export
forgetOutcome : Maybe (s, PartialMap s, o) -> Maybe (s, PartialMap s)
forgetOutcome Nothing = Nothing
forgetOutcome (Just (next, undo, _)) = Just (next, undo)

public export
forwardResult : Maybe (s, PartialMap s) -> Maybe s
forwardResult Nothing = Nothing
forwardResult (Just (next, _)) = Just next

public export
undoResult : Maybe (s, PartialMap s) -> PartialMap s
undoResult Nothing = \_ => Nothing
undoResult (Just (_, undo)) = undo

public export
attachUndo : PartialMap s -> Maybe (s, PartialMap s) -> Maybe (s, PartialMap s)
attachUndo undo Nothing = Nothing
attachUndo undo (Just (next, rest)) = Just (next, partialCompose undo rest)

public export
branch : (o -> PartialEffFn s) -> Maybe (s, PartialMap s, o) -> Maybe (s, PartialMap s)
branch rest Nothing = Nothing
branch rest (Just (next, undo, out)) = attachUndo undo (rest out next)

public export
data EffectRelated : (eq : Equivalence s) ->
  Maybe (s, PartialMap s) -> Maybe (s, PartialMap s) -> Type where
  EffectUndefined : EffectRelated eq Nothing Nothing
  EffectDefined : relation eq left right -> PartialMapsRelated eq inv inv' ->
    EffectRelated eq (Just (left, inv)) (Just (right, inv'))

public export
EffectRespects : {s : Type} -> (eq : Equivalence s) -> PartialEffFn s -> Type
EffectRespects eq e = {x, y : s} -> relation eq x y -> EffectRelated eq (e x) (e y)

public export
0 branchRespects : (eq : Equivalence s) -> (cont : o -> PartialEffFn s) ->
  ((out : o) -> EffectRespects eq (cont out)) ->
  {0 l, r : Maybe (s, PartialMap s, o)} -> OperationResultsRelated eq l r ->
  EffectRelated eq (branch cont l) (branch cont r)
branchRespects eq cont tails ResultsUndefined = EffectUndefined
branchRespects eq cont tails (ResultsDefined {resultLeft} xy Refl uv) =
  attachRelated eq uv (tails resultLeft xy)
  where
  0 attachRelated : (e : Equivalence t) -> {0 u, v : PartialMap t} ->
    {0 p,q : Maybe (t, PartialMap t)} -> PartialMapsRelated e u v ->
    EffectRelated e p q -> EffectRelated e (attachUndo u p) (attachUndo v q)
  attachRelated e uv EffectUndefined = EffectUndefined
  attachRelated e uv (EffectDefined {inv} {inv'} xy gh) =
    EffectDefined xy (composeRelated e _ _ inv inv' uv gh)

||| A defined foreign move takes a successful local successor to the same
||| observational class as the successor after the foreign move.
public export
data EffectMove : (eq : Equivalence s) -> (foreign : PartialMap s) ->
  Maybe (s, PartialMap s) -> Maybe (s, PartialMap s) -> Type where
  MoveUndefined : EffectMove eq foreign Nothing Nothing
  MoveDefined : foreign l = Just through -> relation eq through r ->
    PartialMapsRelated eq u v -> EffectMove eq foreign (Just (l,u)) (Just (r,v))

public export
data OutcomeMove : (eq : Equivalence s) -> (foreign : PartialMap s) ->
  Maybe (s, PartialMap s, o) -> Maybe (s, PartialMap s, o) -> Type where
  OutcomeMoveUndefined : OutcomeMove eq foreign Nothing Nothing
  OutcomeMoveDefined : foreign l = Just through -> relation eq through r ->
    PartialMapsRelated eq u v ->
    OutcomeMove eq foreign (Just (l,u,out)) (Just (r,v,out))

0 moveThenRelated : (eq : Equivalence s) -> {0 foreign : PartialMap s} ->
  {0 l, m, r : Maybe (s, PartialMap s)} ->
  EffectMove eq foreign l m -> EffectRelated eq m r -> EffectMove eq foreign l r
moveThenRelated eq MoveUndefined EffectUndefined = MoveUndefined
moveThenRelated eq (MoveDefined step xy uv) (EffectDefined yz vw) =
  MoveDefined step (transitive eq xy yz)
    (\ab => partialTrans eq (uv ab) (vw (reflexive eq _)))

0 moveAttach : (eq : Equivalence s) -> {0 foreign, u, v : PartialMap s} ->
  {0 l, r : Maybe (s, PartialMap s)} -> PartialMapsRelated eq u v ->
  EffectMove eq foreign l r -> EffectMove eq foreign (attachUndo u l) (attachUndo v r)
moveAttach eq uv MoveUndefined = MoveUndefined
moveAttach eq uv (MoveDefined step xy gh) =
  MoveDefined step xy (composeRelated eq _ _ _ _ uv gh)

||| The outcome equality chooses literally the same continuation on both sides.
public export
0 branchMoved : (eq : Equivalence s) -> (foreign : PartialMap s) ->
  (cont : o -> PartialEffFn s) -> ((b : o) -> EffectRespects eq (cont b)) ->
  ((b : o) -> (x, y : s) -> foreign x = Just y ->
    EffectMove eq foreign (cont b x) (cont b y)) ->
  {0 l, r : Maybe (s, PartialMap s, o)} -> OutcomeMove eq foreign l r ->
  EffectMove eq foreign (branch cont l) (branch cont r)
branchMoved eq foreign cont respects moved OutcomeMoveUndefined = MoveUndefined
branchMoved eq foreign cont respects moved (OutcomeMoveDefined {out} step xy uv) =
  moveAttach eq uv (moveThenRelated eq (moved out _ _ step) (respects out xy))

0 forwardAttach : (u : PartialMap s) -> (r : Maybe (s, PartialMap s)) ->
  forwardResult (attachUndo u r) = forwardResult r
forwardAttach u Nothing = Refl
forwardAttach u (Just (_, _)) = Refl

public export
0 branchBlocked : (foreign : PartialMap s) -> (cont : o -> PartialEffFn s) ->
  ((b : o) -> (x : s) -> foreign x = Nothing ->
    bindPartial foreign (forwardResult (cont b x)) = Nothing) ->
  (head : Maybe (s, PartialMap s, o)) ->
  bindPartial foreign (forwardResult (forgetOutcome head)) = Nothing ->
  bindPartial foreign (forwardResult (branch cont head)) = Nothing
branchBlocked foreign cont tails Nothing gone = Refl
branchBlocked foreign cont tails (Just (x, u, b)) gone =
  rewrite forwardAttach u (cont b x) in tails b x gone

0 movesForward : (eq : Equivalence s) -> {0 foreign : PartialMap s} ->
  {0 l, r : Maybe (s, PartialMap s)} -> EffectMove eq foreign l r ->
  PartialRelated s (relation eq) (forwardResult r) (bindPartial foreign (forwardResult l))
movesForward eq MoveUndefined = PartialUndefined
movesForward eq (MoveDefined step lr uv) = rewrite step in PartialDefined (symmetric eq lr)

public export
0 forwardCommutesFromMoves : (eq : Equivalence s) -> (foreign : PartialMap s) ->
  (eff : PartialEffFn s) ->
  ((x : s) -> foreign x = Nothing -> bindPartial foreign (forwardResult (eff x)) = Nothing) ->
  ((x, y : s) -> foreign x = Just y -> EffectMove eq foreign (eff x) (eff y)) ->
  PartialCommute eq (\x => forwardResult (eff x)) foreign
forwardCommutesFromMoves eq foreign eff blocked moved x =
  rewrite bindCompose (\y => forwardResult (eff y)) foreign x in
  rewrite bindCompose foreign (\y => forwardResult (eff y)) x in
  go (foreign x) Refl
  where
  0 go : (f : Maybe s) -> foreign x = f -> PartialRelated s (relation eq)
    (bindPartial (\y => forwardResult (eff y)) f) (bindPartial foreign (forwardResult (eff x)))
  go Nothing step = rewrite blocked x step in PartialUndefined
  go (Just y) step = movesForward eq (moved x y step)

public export
0 moveYields : (eq : Equivalence s) -> {0 foreign : PartialMap s} ->
  {0 l, r : Maybe (s, PartialMap s)} -> EffectMove eq foreign l r ->
  PartialEffectYieldAgreement s eq l r
moveYields eq MoveUndefined = PartialEffectBothUndefined
moveYields eq (MoveDefined _ _ uv) = PartialEffectYieldsAgree (relatedImpliesEquivalent eq uv)

0 mkOutcomePresent : (eq : Equivalence s) -> (foreign : PartialMap s) ->
  (lx, rx : s) -> (u, v : PartialMap s) -> (out : o) ->
  {0 fx : Maybe s} -> PartialRelated s (relation eq) (Just rx) fx -> foreign lx = fx ->
  PartialMapsRelated eq u v -> OutcomeMove eq foreign (Just (lx,u,out)) (Just (rx,v,out))
mkOutcomePresent eq foreign lx rx u v out (PartialDefined xy) step uv =
  OutcomeMoveDefined step (symmetric eq xy) uv

||| Strengthen (35) with the commuting square and the known respect of the
||| inverse at the right origin, as required to compose the two inverses.
public export
0 mkOutcomeMove : (eq : Equivalence s) -> (foreign : PartialMap s) ->
  {0 l, r : Maybe (s, PartialMap s, o)} -> LiftedOutcomeAgreement s eq l r ->
  OperationResultsRelated eq r r ->
  PartialRelated s (relation eq) (forwardResult (forgetOutcome r))
    (bindPartial foreign (forwardResult (forgetOutcome l))) ->
  OutcomeMove eq foreign l r
mkOutcomeMove eq foreign LiftedOutcomesUndefined _ _ = OutcomeMoveUndefined
mkOutcomeMove eq foreign (LiftedOutcomesAgree Refl uv) (ResultsDefined _ _ vv) square =
  mkOutcomePresent eq foreign _ _ _ _ _ square Refl (equivalentRespects eq uv vv)

public export
0 branchUndo : (eq : Equivalence s) -> (foreign : PartialMap s) ->
  (cont : o -> PartialEffFn s) ->
  ((b : o) -> (x : s) -> PartialCommute eq (undoResult (cont b x)) foreign) ->
  (head : Maybe (s, PartialMap s, o)) ->
  PartialCommute eq (undoResult (forgetOutcome head)) foreign ->
  OperationResultsRelated eq head head ->
  PartialCommute eq (undoResult (branch cont head)) foreign
branchUndo eq foreign cont tails Nothing hu respect = nowhereCommutes eq foreign
branchUndo eq foreign cont tails (Just (x,u,b)) hu (ResultsDefined _ _ uu) =
  go (cont b x) Refl
  where
  0 go : (r : Maybe (s, PartialMap s)) -> cont b x = r ->
    PartialCommute eq (undoResult (attachUndo u r)) foreign
  go Nothing ran = nowhereCommutes eq foreign
  go (Just (y,v)) ran = composeCommutes eq u v foreign uu hu
    (replace {p = \z => PartialCommute eq (undoResult z) foreign} ran (tails b x))

public export
0 forwardRespects : (eq : Equivalence s) -> {0 l, r : Maybe (s, PartialMap s)} ->
  EffectRelated eq l r -> PartialRelated s (relation eq) (forwardResult l) (forwardResult r)
forwardRespects eq EffectUndefined = PartialUndefined
forwardRespects eq (EffectDefined pr _) = PartialDefined pr

public export
0 undoRespects : (eq : Equivalence s) -> {0 r : Maybe (s, PartialMap s)} ->
  EffectRelated eq r r -> PartialMapsRelated eq (undoResult r) (undoResult r)
undoRespects eq EffectUndefined _ = PartialUndefined
undoRespects eq (EffectDefined _ uv) pr = uv pr

public export
0 generatorForward : (eff : PartialEffFn s) -> (x : s) ->
  partialEffGeneratorMap {eff} PartialEffForward x = forwardResult (eff x)
generatorForward eff x with (eff x)
  _ | Nothing = Refl
  _ | Just (next,undo) = Refl

public export
0 generatorUndo : (eff : PartialEffFn s) -> (origin, x : s) ->
  partialEffGeneratorMap {eff} (PartialEffYielded origin) x = undoResult (eff origin) x
generatorUndo eff origin x with (eff origin)
  _ | Nothing = Refl
  _ | Just (next,undo) = Refl

public export
0 generatorRespects : (eq : Equivalence s) -> (eff : PartialEffFn s) ->
  EffectRespects eq eff -> (g : PartialEffGenerator s eff) ->
  PartialMapsRelated eq (partialEffGeneratorMap g) (partialEffGeneratorMap g)
generatorRespects eq eff resp PartialEffForward {x} {y} pr =
  rewrite generatorForward eff x in rewrite generatorForward eff y in
  forwardRespects eq (resp pr)
generatorRespects eq eff resp (PartialEffYielded origin) {x} {y} pr =
  rewrite generatorUndo eff origin x in rewrite generatorUndo eff origin y in
  undoRespects eq (resp (reflexive eq origin)) pr

public export
0 transformationRespects : (eq : Equivalence s) -> (eff : PartialEffFn s) ->
  EffectRespects eq eff -> (t : PartialEffTransformation s eff) ->
  PartialMapsRelated eq (runPartialEffTransformation t) (runPartialEffTransformation t)
transformationRespects eq eff resp PartialEffIdentityT = \pr => PartialDefined pr
transformationRespects eq eff resp (PartialEffGeneratorT g) = generatorRespects eq eff resp g
transformationRespects eq eff resp (PartialEffComposeT after before) =
  composeRelated eq _ _ _ _ (transformationRespects eq eff resp after)
    (transformationRespects eq eff resp before)

||| Lemma 18(1), from a generator-wise law to the entire transformation monoid.
public export
0 transformationsCommuteWith : (eq : Equivalence s) -> (eff : PartialEffFn s) ->
  EffectRespects eq eff -> (f : PartialMap s) ->
  ((g : PartialEffGenerator s eff) -> PartialCommute eq (partialEffGeneratorMap g) f) ->
  (t : PartialEffTransformation s eff) -> PartialCommute eq (runPartialEffTransformation t) f
transformationsCommuteWith eq eff resp f commute PartialEffIdentityT = identityCommutes eq f
transformationsCommuteWith eq eff resp f commute (PartialEffGeneratorT g) = commute g
transformationsCommuteWith eq eff resp f commute (PartialEffComposeT after before) =
  composeCommutes eq _ _ f (transformationRespects eq eff resp after)
    (transformationsCommuteWith eq eff resp f commute after)
    (transformationsCommuteWith eq eff resp f commute before)

public export
record StageLaw (eq : Equivalence s) (head : OutcomeEff s o)
                (foreign : PartialMap s) where
  constructor MkStageLaw
  0 stageBlocked : (x : s) -> foreign x = Nothing ->
    bindPartial foreign (forwardResult (forgetOutcome (head x))) = Nothing
  0 stageMoved : (x, y : s) -> foreign x = Just y -> OutcomeMove eq foreign (head x) (head y)
  0 stageUndoCommutes : (x : s) ->
    PartialCommute eq (undoResult (forgetOutcome (head x))) foreign

0 absentByRelated : {0 a : Maybe s} -> PartialRelated s r Nothing a -> a = Nothing
absentByRelated PartialUndefined = Refl

public export
0 stageLawFromCommute : (eq : Equivalence s) -> (head : OutcomeEff s o) ->
  (foreign : PartialMap s) ->
  ((y : s) -> OperationResultsRelated eq (head y) (head y)) ->
  PartialCommute eq (\x => forwardResult (forgetOutcome (head x))) foreign ->
  ((x, y : s) -> foreign x = Just y -> LiftedOutcomeAgreement s eq (head x) (head y)) ->
  ((x : s) -> PartialCommute eq (undoResult (forgetOutcome (head x))) foreign) ->
  StageLaw eq head foreign
stageLawFromCommute eq head foreign resp sq stable undo = MkStageLaw blocked moved undo
  where
  0 squareAt : (x : s) -> PartialRelated s (relation eq)
    (bindPartial (\y => forwardResult (forgetOutcome (head y))) (foreign x))
    (bindPartial foreign (forwardResult (forgetOutcome (head x))))
  squareAt x = rewrite sym (bindCompose (\y => forwardResult (forgetOutcome (head y))) foreign x) in
    rewrite sym (bindCompose foreign (\y => forwardResult (forgetOutcome (head y))) x) in sq x

  0 blocked : (x : s) -> foreign x = Nothing ->
    bindPartial foreign (forwardResult (forgetOutcome (head x))) = Nothing
  blocked x step = absentByRelated
    (replace {p = \z => PartialRelated s (relation eq)
       (bindPartial (\y => forwardResult (forgetOutcome (head y))) z)
       (bindPartial foreign (forwardResult (forgetOutcome (head x))))} step (squareAt x))

  0 moved : (x, y : s) -> foreign x = Just y -> OutcomeMove eq foreign (head x) (head y)
  moved x y step = mkOutcomeMove eq foreign (stable x y step) (resp y)
    (replace {p = \z => PartialRelated s (relation eq)
       (bindPartial (\t => forwardResult (forgetOutcome (head t))) z)
       (bindPartial foreign (forwardResult (forgetOutcome (head x))))} step (squareAt x))

public export
record EffectLaw (eq : Equivalence s) (eff : PartialEffFn s)
                 (foreign : PartialMap s) where
  constructor MkEffectLaw
  0 effectBlocked : (x : s) -> foreign x = Nothing ->
    bindPartial foreign (forwardResult (eff x)) = Nothing
  0 effectMoved : (x, y : s) -> foreign x = Just y -> EffectMove eq foreign (eff x) (eff y)
  0 effectUndoCommutes : (x : s) -> PartialCommute eq (undoResult (eff x)) foreign

public export
0 identityEffectLaw : (eq : Equivalence s) -> (foreign : PartialMap s) ->
  EffectLaw eq (\x => Just (x, DGamma.Unified.partialIdentity)) foreign
identityEffectLaw eq foreign = MkEffectLaw
  (\x => id) (\x,y,step => MoveDefined step (reflexive eq y) PartialDefined)
  (\_ => identityCommutes eq foreign)

public export
0 branchEffectLaw : (eq : Equivalence s) -> (foreign : PartialMap s) ->
  (head : OutcomeEff s o) -> ((x : s) -> OperationResultsRelated eq (head x) (head x)) ->
  StageLaw eq head foreign -> (cont : o -> PartialEffFn s) ->
  ((b : o) -> EffectRespects eq (cont b)) -> ((b : o) -> EffectLaw eq (cont b) foreign) ->
  EffectLaw eq (\x => branch cont (head x)) foreign
branchEffectLaw eq foreign head resp law cont crespects claws = MkEffectLaw
  (\x,step => branchBlocked foreign cont (\b => effectBlocked (claws b))
    (head x) (stageBlocked law x step))
  (\x,y,step => branchMoved eq foreign cont crespects (\b => effectMoved (claws b))
    (stageMoved law x y step))
  (\x => branchUndo eq foreign cont (\b => effectUndoCommutes (claws b))
    (head x) (stageUndoCommutes law x) (resp x))

public export
0 commuteVia : (eq : Equivalence s) -> (f, f', g : PartialMap s) ->
  ((x : s) -> f x = f' x) -> PartialCommute eq f' g -> PartialCommute eq f g
commuteVia eq f f' g same square x =
  rewrite bindCompose f g x in rewrite bindCompose g f x in
  rewrite same x in
  rewrite bindSame (g x) in
  rewrite sym (bindCompose f' g x) in rewrite sym (bindCompose g f' x) in square x
  where
  0 bindSame : (x : Maybe s) -> bindPartial f x = bindPartial f' x
  bindSame Nothing = Refl
  bindSame (Just y) = same y

public export
0 lawCommutes : (eq : Equivalence s) -> (eff : PartialEffFn s) -> (foreign : PartialMap s) ->
  EffectLaw eq eff foreign -> (g : PartialEffGenerator s eff) ->
  PartialCommute eq (partialEffGeneratorMap g) foreign
lawCommutes eq eff foreign law PartialEffForward =
  commuteVia eq _ _ foreign (generatorForward eff)
    (forwardCommutesFromMoves eq foreign eff (effectBlocked law) (effectMoved law))
lawCommutes eq eff foreign law (PartialEffYielded origin) =
  commuteVia eq _ _ foreign (generatorUndo eff origin) (effectUndoCommutes law origin)

public export
0 effectLawVia : (eq : Equivalence s) -> (f, f' : PartialEffFn s) ->
  (foreign : PartialMap s) -> ((x : s) -> f x = f' x) ->
  EffectLaw eq f' foreign -> EffectLaw eq f foreign
effectLawVia eq f f' foreign same law = MkEffectLaw
  (\x => rewrite same x in effectBlocked law x)
  (\x,y => rewrite same x in rewrite same y in effectMoved law x y)
  (\x => rewrite same x in effectUndoCommutes law x)
