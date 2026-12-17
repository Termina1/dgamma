module DGamma.Section3ContextEffects

import DGamma.Coeffects
import DGamma.Core
import DGamma.Effects
import public DGamma.Section3Context
import DGamma.Unified
import Decidable.Equality

%default total

||| Section 3.1, Definition 3 on one guarded layer; the outer Sigma is framed.
public export
trackLayer : {0 sigma : Type} -> (n : Nat) -> EndoAt n sigma -> EndoAt n sigma ->
  ContextAt (S n) sigma -> ContextAt (S n) sigma
trackLayer {sigma} n f g (child, acc, outer) =
  (runAt {sigma} n f child, composeAt {sigma} n acc g, outer)

0 trackLayerCut : {0 sigma : Type} -> (n : Nat) -> (f, g : EndoAt (S n) sigma) ->
  (x : ContextAt (S (S n)) sigma) ->
  cutAt {sigma} (S n) (trackLayer {sigma} (S n) f g x) =
    trackLayer {sigma} n (cutEndo {sigma} n f) (cutEndo {sigma} n g)
      (cutAt {sigma} (S n) x)
trackLayerCut {sigma} n f g (x, a, s) =
  cong (\y => (y, composeAt {sigma} n (cutEndo {sigma} n a) (cutEndo {sigma} n g), s))
    (applyCut {sigma} n f x)

mutual
  public export
  trackAt : {0 sigma : Type} -> (n : Nat) -> EndoAt n sigma -> EndoAt n sigma ->
    EndoAt (S n) sigma
  trackAt {sigma} Z f g = RefineMap () (trackLayer {sigma} Z f g) (\_ => Refl)
  trackAt {sigma} (S n) f g =
    RefineMap (trackAt {sigma} n (cutEndo {sigma} n f) (cutEndo {sigma} n g))
      (trackLayer {sigma} (S n) f g) (\x => trans (trackLayerCut {sigma} n f g x)
        (sym (runTrackAt {sigma} n (cutEndo {sigma} n f) (cutEndo {sigma} n g)
          (cutAt {sigma} (S n) x))))

  public export
  0 runTrackAt : {0 sigma : Type} -> (n : Nat) -> (f, g : EndoAt n sigma) ->
    (x : ContextAt (S n) sigma) ->
    runAt {sigma} (S n) (trackAt {sigma} n f g) x = trackLayer {sigma} n f g x
  runTrackAt Z f g x = Refl
  runTrackAt (S n) f g x = Refl

||| A Definition-8 effect with compatible outputs: both the resulting state
||| and the inverse chosen at an origin commute with a drop in observation.
public export
record LimitEffect (sigma : Type) where
  constructor MkLimitEffect
  effectAt : (n : Nat) -> ContextAt n sigma -> (ContextAt n sigma, EndoAt n sigma)
  0 effectStateCut : (n : Nat) -> (x : ContextAt (S n) sigma) ->
    cutAt {sigma} n (fst (effectAt (S n) x)) = fst (effectAt n (cutAt {sigma} n x))
  0 effectInverseCut : (n : Nat) -> (x : ContextAt (S n) sigma) ->
    cutEndo {sigma} n (snd (effectAt (S n) x)) = snd (effectAt n (cutAt {sigma} n x))

public export
limitNext : LimitEffect sigma -> GammaInfinity sigma -> GammaInfinity sigma
limitNext {sigma} e x = MkGammaInfinity
  (\n => fst (effectAt e n (contextAt x n)))
  (\n => trans (effectStateCut e n (contextAt x (S n)))
    (cong (fst . effectAt e n) (contextCommutes x n)))

public export
limitInverse : LimitEffect sigma -> GammaInfinity sigma -> LimitEndo sigma
limitInverse {sigma} e x = MkLimitEndo
  (\n => snd (effectAt e n (contextAt x n)))
  (\n => trans (effectInverseCut e n (contextAt x (S n)))
    (cong (snd . effectAt e n) (contextCommutes x n)))

||| Interpret the effect on the unbounded carrier, with an explicit inverse.
public export
runLimitEffect : LimitEffect sigma -> EffFn (GammaInfinity sigma)
runLimitEffect e x = (limitNext e x, applyEndo (limitInverse e x))

0 unitSame : (u, v : ()) -> u = v
unitSame () () = Refl

mutual
  public export
  forwardAt : {0 sigma : Type} -> LimitEffect sigma -> (n : Nat) -> EndoAt n sigma
  forwardAt e Z = ()
  forwardAt {sigma} e (S n) = RefineMap (forwardAt e n) (fst . effectAt e (S n))
    (\x => trans (effectStateCut e n x) (sym (runForwardAt e n (cutAt {sigma} n x))))

  public export
  0 runForwardAt : {0 sigma : Type} -> (e : LimitEffect sigma) ->
    (m : Nat) -> (x : ContextAt m sigma) ->
    runAt {sigma} m (forwardAt e m) x = fst (effectAt e m x)
  runForwardAt e Z x = unitSame x (fst (effectAt e Z x))
  runForwardAt e (S m) x = Refl

public export
forwardEndo : LimitEffect sigma -> LimitEndo sigma
forwardEndo e = MkLimitEndo (forwardAt e) (\n => Refl)

public export
liftAt : {0 sigma : Type} -> LimitEffect sigma -> (n : Nat) ->
  ContextAt n sigma -> (ContextAt n sigma, EndoAt n sigma)
liftAt e Z x = ((), ())
liftAt {sigma} e (S n) (x, a, s) =
  ((fst (effectAt e n x), composeAt {sigma} n a (snd (effectAt e n x)), s),
   trackAt {sigma} n (snd (effectAt e n x)) (forwardAt e n))

0 liftStateCut : {0 sigma : Type} -> (e : LimitEffect sigma) ->
  (n : Nat) -> (x : ContextAt (S n) sigma) ->
  cutAt {sigma} n (fst (liftAt e (S n) x)) = fst (liftAt e n (cutAt {sigma} n x))
liftStateCut e Z x = Refl
liftStateCut {sigma} e (S n) (x, a, s) =
  rewrite effectStateCut e n x in rewrite effectInverseCut e n x in Refl

0 liftInverseCut : {0 sigma : Type} -> (e : LimitEffect sigma) ->
  (n : Nat) -> (x : ContextAt (S n) sigma) ->
  cutEndo {sigma} n (snd (liftAt e (S n) x)) = snd (liftAt e n (cutAt {sigma} n x))
liftInverseCut e Z (x, a, s) = Refl
liftInverseCut e (S n) (x, a, s) = rewrite effectInverseCut e n x in Refl

||| Section 3.1 Definition 12, now an endomorphism of coherent effect
||| functions on GammaInfinity. Its result can itself be lifted again.
public export
liftEffect : LimitEffect sigma -> LimitEffect sigma
liftEffect e = MkLimitEffect (liftAt e) (liftStateCut e) (liftInverseCut e)

||| Definition 12's forward equation, including the composed accumulator.
public export
0 liftForwardEquation : (e : LimitEffect sigma) -> (origin : GammaInfinity sigma) ->
  ContextPointwise (fst (runLimitEffect (liftEffect e) origin))
    (packGamma (limitNext e (gammaCurrent origin))
      (composeEndo (gammaAccumulator origin) (limitInverse e (gammaCurrent origin)))
      (gammaCoeffects origin))
liftForwardEquation e origin Z = Refl
liftForwardEquation {sigma} e origin (S n) =
  equation n (contextAt origin (S n)) (coeffectsAt origin n)
  where
  0 equation : (n : Nat) -> (layer : ContextAt (S n) sigma) ->
    snd (snd layer) = gammaCoeffects origin -> fst (liftAt e (S n) layer) =
    (fst (effectAt e n (fst layer)),
     composeAt {sigma} n (Builtin.fst (Builtin.snd layer))
       (Builtin.snd (effectAt e n (Builtin.fst layer))),
     gammaCoeffects origin)
  equation n (x, a, s) same = cong
    (\outer => (fst (effectAt e n x), composeAt {sigma} n a (snd (effectAt e n x)), outer)) same

||| Definition 12's yielded inverse is a track with the directions swapped.
||| Its forward projection is the original inverse, at every probe (Thm 14).
public export
0 liftInverseEquation :
  (e : LimitEffect sigma) -> (origin, probe : GammaInfinity sigma) ->
  ContextPointwise (snd (runLimitEffect (liftEffect e) origin) probe)
    (packGamma (applyEndo (limitInverse e (gammaCurrent origin)) (gammaCurrent probe))
      (composeEndo (gammaAccumulator probe) (forwardEndo e)) (gammaCoeffects probe))
liftInverseEquation e origin probe Z = unitSame (contextAt probe Z) ()
liftInverseEquation {sigma} e origin probe (S n) =
  equation n (contextAt origin (S n)) (contextAt probe (S n)) (coeffectsAt probe n)
  where
  0 equation : (n : Nat) -> (layer, test : ContextAt (S n) sigma) ->
    snd (snd test) = gammaCoeffects probe ->
    runAt {sigma} (S n) (snd (liftAt e (S n) layer)) test =
    (runAt {sigma} n (snd (effectAt e n (fst layer))) (fst test),
     composeAt {sigma} n (Builtin.fst (Builtin.snd test)) (forwardAt e n), gammaCoeffects probe)
  equation n (x, a, s) (y, b, t) same = trans
    (runTrackAt {sigma} n (snd (effectAt e n x)) (forwardAt e n) (y, b, t))
    (cong (\outer => (runAt {sigma} n (snd (effectAt e n x)) y,
      composeAt {sigma} n b (forwardAt e n), outer)) same)

||| The Definition-8 witness at all finite observations. No inverse law at
||| probes other than the effect's actual result is imposed.
public export
0 WitnessedLimitEffect : LimitEffect sigma -> Type
WitnessedLimitEffect {sigma} e = (n : Nat) -> (x : ContextAt n sigma) ->
  runAt {sigma} n (snd (effectAt e n x)) (fst (effectAt e n x)) = x

public export
0 liftedUndoCurrent : (e : LimitEffect sigma) -> WitnessedLimitEffect e ->
  (origin : GammaInfinity sigma) ->
  let result = runLimitEffect (liftEffect e) origin in
  ContextPointwise (gammaCurrent (snd result (fst result))) (gammaCurrent origin)
liftedUndoCurrent {sigma} e witnessed origin n =
  trans (cong Builtin.fst (liftInverseEquation e origin (limitNext (liftEffect e) origin) (S n)))
    (trans (cong (runAt {sigma} n (endoAt (limitInverse e (gammaCurrent origin)) n))
      (cong Builtin.fst (liftForwardEquation e origin (S n))))
      (witnessed n (contextAt (gammaCurrent origin) n)))

||| Definition 6 on the guarded carrier. It applies the outer accumulator to
||| the child and resets this level, leaving the outer coeffects alone.
public export
recoverGamma : GammaInfinity sigma -> GammaInfinity sigma
recoverGamma x = packGamma (applyEndo (gammaAccumulator x) (gammaCurrent x))
  identityEndo (gammaCoeffects x)

recoverLayer : {0 sigma : Type} -> (n : Nat) -> ContextAt (S n) sigma -> ContextAt (S n) sigma
recoverLayer {sigma} n (x, a, s) = (runAt {sigma} n a x, idAt {sigma} n, s)

0 observeRecovery : {0 sigma : Type} -> (x : GammaInfinity sigma) -> (n : Nat) ->
  contextAt (recoverGamma x) (S n) = recoverLayer {sigma} n (contextAt x (S n))
observeRecovery {sigma} x n = observation (contextAt x (S n)) (coeffectsAt x n)
  where
  0 observation : (layer : ContextAt (S n) sigma) -> snd (snd layer) = gammaCoeffects x ->
    (runAt {sigma} n (Builtin.fst (Builtin.snd layer)) (Builtin.fst layer),
      idAt {sigma} n, gammaCoeffects x) = recoverLayer {sigma} n layer
  observation (child, a, s) same = cong (\t => (runAt {sigma} n a child, idAt {sigma} n, t)) (sym same)

0 undoRecoveryAt : {0 sigma : Type} -> (e : LimitEffect sigma) -> WitnessedLimitEffect e ->
  (n : Nat) -> (layer : ContextAt (S n) sigma) ->
  recoverLayer {sigma} n
    (runAt {sigma} (S n) (snd (liftAt e (S n) layer)) (fst (liftAt e (S n) layer))) =
  recoverLayer {sigma} n layer
undoRecoveryAt {sigma} e witnessed n (x, a, s) =
  trans (cong (recoverLayer {sigma} n)
    (runTrackAt {sigma} n (snd (effectAt e n x)) (forwardAt e n)
      (fst (effectAt e n x), composeAt {sigma} n a (snd (effectAt e n x)), s)))
    (cong (\y => (y, idAt {sigma} n, s))
      (restore (forwardAt e n) (snd (effectAt e n x)) (fst (effectAt e n x))
        (runForwardAt e n x) (witnessed n x)))
  where
  0 restore : (fwd, undo : EndoAt n sigma) -> (next : ContextAt n sigma) ->
    runAt {sigma} n fwd x = next -> runAt {sigma} n undo next = x ->
    runAt {sigma} n (composeAt {sigma} n (composeAt {sigma} n a undo) fwd)
      (runAt {sigma} n undo next) = runAt {sigma} n a x
  restore fwd undo next sends returns = trans
    (runComposeAt {sigma} n (composeAt {sigma} n a undo) fwd (runAt {sigma} n undo next))
    (trans (cong (runAt {sigma} n (composeAt {sigma} n a undo))
      (trans (cong (runAt {sigma} n fwd) returns) sends))
      (trans (runComposeAt {sigma} n a undo next) (cong (runAt {sigma} n a) returns)))

||| Theorem 15: the lift's yielded inverse restores the recovery invariant.
||| This does not claim that it restores the entire accumulator at all probes.
public export
0 liftedUndoRecovery : (e : LimitEffect sigma) -> WitnessedLimitEffect e ->
  (origin : GammaInfinity sigma) ->
  let result = runLimitEffect (liftEffect e) origin in
  ContextPointwise (recoverGamma (snd result (fst result))) (recoverGamma origin)
liftedUndoRecovery e witnessed origin Z = Refl
liftedUndoRecovery {sigma} e witnessed origin (S n) =
  trans (observeRecovery (snd (runLimitEffect (liftEffect e) origin)
    (limitNext (liftEffect e) origin)) n)
    (trans (undoRecoveryAt e witnessed n (contextAt origin (S n)))
      (sym (observeRecovery origin n)))

editCoeffectsAt : {0 sigma : Type} -> (n : Nat) -> (sigma -> sigma) ->
  ContextAt n sigma -> ContextAt n sigma
editCoeffectsAt Z f x = x
editCoeffectsAt (S n) f (x, a, s) = (x, a, f s)

0 editCoeffectsCut : {0 sigma : Type} -> (n : Nat) -> (f : sigma -> sigma) ->
  (x : ContextAt (S n) sigma) ->
  cutAt {sigma} n (editCoeffectsAt {sigma} (S n) f x) =
  editCoeffectsAt {sigma} n f (cutAt {sigma} n x)
editCoeffectsCut Z f x = Refl
editCoeffectsCut (S n) f (x, a, s) = Refl

mutual
  mapCoeffectsAt : {0 sigma : Type} -> (n : Nat) -> (sigma -> sigma) -> EndoAt n sigma
  mapCoeffectsAt Z f = ()
  mapCoeffectsAt {sigma} (S n) f = RefineMap (mapCoeffectsAt n f)
    (editCoeffectsAt {sigma} (S n) f) (\x => trans (editCoeffectsCut n f x)
      (sym (runMapCoeffectsAt n f (cutAt {sigma} n x))))

  0 runMapCoeffectsAt : {0 sigma : Type} -> (n : Nat) -> (f : sigma -> sigma) ->
    (x : ContextAt n sigma) ->
    runAt {sigma} n (mapCoeffectsAt n f) x = editCoeffectsAt n f x
  runMapCoeffectsAt Z f x = Refl
  runMapCoeffectsAt (S n) f x = Refl

coeffectsEffectAt : {0 sigma : Type} -> EffFn sigma -> (n : Nat) ->
  ContextAt n sigma -> (ContextAt n sigma, EndoAt n sigma)
coeffectsEffectAt e Z x = (x, ())
coeffectsEffectAt e (S n) (x, a, s) =
  ((x, a, fst (e s)), mapCoeffectsAt (S n) (snd (e s)))

||| Embed an effect on Sigma, framing the child and accumulator. The yielded
||| inverse acts on Sigma at the probe, not on the original input table.
public export
coeffectsEffect : EffFn sigma -> LimitEffect sigma
coeffectsEffect {sigma} e = MkLimitEffect (coeffectsEffectAt e) stateCut inverseCut
  where
  0 stateCut : (n : Nat) -> (x : ContextAt (S n) sigma) ->
    cutAt {sigma} n (fst (coeffectsEffectAt e (S n) x)) =
    fst (coeffectsEffectAt e n (cutAt {sigma} n x))
  stateCut Z x = Refl
  stateCut (S n) (x, a, s) = Refl

  0 inverseCut : (n : Nat) -> (x : ContextAt (S n) sigma) ->
    cutEndo {sigma} n (snd (coeffectsEffectAt e (S n) x)) =
    snd (coeffectsEffectAt e n (cutAt {sigma} n x))
  inverseCut Z (x, a, s) = Refl
  inverseCut (S n) (x, a, s) = Refl

public export
0 coeffectsWitnessed : (e : EffStar sigma) -> WitnessedLimitEffect (coeffectsEffect (runEff e))
coeffectsWitnessed e Z x = Refl
coeffectsWitnessed {sigma} e (S n) (x, a, s) =
  trans (runMapCoeffectsAt (S n) (snd (runEff e s)) (x, a, fst (runEff e s)))
    (cong (\outer => (x, a, outer)) (witnessed e s))

public export
0 coeffectsEffectForward : (e : EffFn sigma) -> (x : GammaInfinity sigma) ->
  gammaCoeffects (fst (runLimitEffect (coeffectsEffect e) x)) = fst (e (gammaCoeffects x))
coeffectsEffectForward e x = outerEquation (contextAt x 1)
  where
  0 outerEquation : (layer : ContextAt 1 sigma) ->
    snd (snd (fst (coeffectsEffectAt e 1 layer))) = fst (e (snd (snd layer)))
  outerEquation (child, a, s) = Refl

public export
0 coeffectsEffectUndo : (e : EffFn sigma) -> (x, probe : GammaInfinity sigma) ->
  gammaCoeffects (snd (runLimitEffect (coeffectsEffect e) x) probe) =
    snd (e (gammaCoeffects x)) (gammaCoeffects probe)
coeffectsEffectUndo {sigma} e x probe = outerEquation (contextAt x 1) (contextAt probe 1)
  where
  0 outerEquation : (layer, test : ContextAt 1 sigma) ->
    snd (snd (runAt {sigma} 1 (snd (coeffectsEffectAt e 1 layer)) test)) =
    snd (e (snd (snd layer))) (snd (snd test))
  outerEquation (child, a, s) (test, b, t) = Refl

-- A nontrivial child operation changes only the child's Sigma when lifted;
-- the tracked inverse recovers it. The outer Sigma is a separate observation.
0 liftedChildChanges :
  let original = packGamma (emptyGamma False) identityEndo True
      result = runLimitEffect (liftEffect (coeffectsEffect (\b => (not b, not)))) original
   in (gammaCoeffects (fst result) = True,
       gammaCoeffects (gammaCurrent (fst result)) = True,
       gammaCoeffects (gammaCurrent (snd result (fst result))) = False)
liftedChildChanges = (Refl, Refl, Refl)

||| Definition 33 uses precisely the outer coeffect projection.
public export
0 GammaRelated : {key : Type} -> {value : key -> Type} -> DecEq key =>
  ((k : key) -> Equivalence (value k)) ->
  GammaInfinity (CoeffectContext key value) -> GammaInfinity (CoeffectContext key value) -> Type
GammaRelated {key} {value} = StateRelated {key} {value} gammaCoeffects

public export
putGammaCoeffects : sigma -> GammaInfinity sigma -> GammaInfinity sigma
putGammaCoeffects outer x = packGamma (gammaCurrent x) (gammaAccumulator x) outer

||| Section 3.2's partial table effects act on the outer Sigma. Undefined
||| forwards and inverses stay undefined; the hierarchy is framed at each call.
public export
partialCoeffectsEffect : PartialEffFn sigma -> PartialEffFn (GammaInfinity sigma)
partialCoeffectsEffect e origin = case e (gammaCoeffects origin) of
  Nothing => Nothing
  Just (after, undo) => Just (putGammaCoeffects after origin,
    \probe => map (\restored => putGammaCoeffects restored probe) (undo (gammaCoeffects probe)))

public export
observePartialCoeffects : GammaInfinity sigma ->
  (GammaInfinity sigma, PartialMap (GammaInfinity sigma)) -> (sigma, Maybe sigma)
observePartialCoeffects probe (after, undo) =
  (gammaCoeffects after, map gammaCoeffects (undo probe))

public export
observePartialAt : (probe : sigma) -> (sigma, PartialMap sigma) -> (sigma, Maybe sigma)
observePartialAt probe (after, undo) = (after, undo probe)

||| Read back both the definedness and the table result at an arbitrary probe.
public export
0 partialCoeffectsReadback :
  (e : PartialEffFn sigma) -> (origin, probe : GammaInfinity sigma) ->
  map (observePartialCoeffects probe) (partialCoeffectsEffect e origin) =
  map (observePartialAt (gammaCoeffects probe)) (e (gammaCoeffects origin))
partialCoeffectsReadback e origin probe with (e (gammaCoeffects origin))
  partialCoeffectsReadback e origin probe | Nothing = Refl
  partialCoeffectsReadback e origin probe | Just (after, undo) =
    cong (\result => Just (after, result)) (undoReadback (undo (gammaCoeffects probe)))
    where
    0 undoReadback : (returned : Maybe sigma) ->
      map DGamma.Section3Context.gammaCoeffects
        (map (\restored => putGammaCoeffects restored probe) returned) = returned
    undoReadback Nothing = Refl
    undoReadback (Just s) = Refl

public export
getGamma : {key : Type} -> {value : key -> Type} -> DecEq key =>
  (k : key) -> GammaInfinity (CoeffectContext key value) -> Maybe (value k)
getGamma k x = DGamma.Coeffects.get k (gammaCoeffects x)

public export
setGamma : {key : Type} -> {value : key -> Type} -> DecEq key =>
  (k : key) -> value k -> PartialEffFn (GammaInfinity (CoeffectContext key value))
setGamma k v = partialCoeffectsEffect
  (\table => map (\result => (coeffectAfter result, runCoeffectUndo (coeffectUndo result)))
    (setFresh k v table))

public export
limitEta : {0 sigma : Type} -> LimitEffect sigma
limitEta {sigma} = MkLimitEffect (\n, x => (x, idAt {sigma} n)) (\n, x => Refl) (\n, x => Refl)

diamondAt : {0 sigma : Type} -> (f, g : LimitEffect sigma) ->
  (n : Nat) -> ContextAt n sigma -> (ContextAt n sigma, EndoAt n sigma)
diamondAt {sigma} f g n x =
  (fst (effectAt f n (fst (effectAt g n x))),
   composeAt {sigma} n (snd (effectAt g n x)) (snd (effectAt f n (fst (effectAt g n x)))))

||| Definition 9's sequencing stays in the coherent effect language; inverses
||| accumulate in reverse order. Thus the effects of several children can be
||| sequenced before lifting them to their parent.
public export
limitDiamond : LimitEffect sigma -> LimitEffect sigma -> LimitEffect sigma
limitDiamond {sigma} f g = MkLimitEffect (diamondAt f g) stateCut inverseCut
  where
  0 stateCut : (n : Nat) -> (x : ContextAt (S n) sigma) ->
    cutAt {sigma} n (fst (diamondAt f g (S n) x)) = fst (diamondAt f g n (cutAt {sigma} n x))
  stateCut n x = rewrite effectStateCut f n (fst (effectAt g (S n) x)) in
    rewrite effectStateCut g n x in Refl

  0 inverseCut : (n : Nat) -> (x : ContextAt (S n) sigma) ->
    cutEndo {sigma} n (snd (diamondAt f g (S n) x)) = snd (diamondAt f g n (cutAt {sigma} n x))
  inverseCut n x = rewrite effectInverseCut g n x in
    rewrite effectInverseCut f n (fst (effectAt g (S n) x)) in
    rewrite effectStateCut g n x in Refl

public export
0 limitDiamondForward : (f, g : LimitEffect sigma) -> (x : GammaInfinity sigma) ->
  ContextPointwise (fst (runLimitEffect (limitDiamond f g) x))
    (fst (diamond (runLimitEffect f) (runLimitEffect g) x))
limitDiamondForward f g x n = Refl

public export
0 limitDiamondInverse : (f, g : LimitEffect sigma) -> (x, probe : GammaInfinity sigma) ->
  ContextPointwise (snd (runLimitEffect (limitDiamond f g) x) probe)
    (snd (diamond (runLimitEffect f) (runLimitEffect g) x) probe)
limitDiamondInverse {sigma} f g x probe n = runComposeAt {sigma} n
  (endoAt (limitInverse g x) n) (endoAt (limitInverse f (limitNext g x)) n) (contextAt probe n)
