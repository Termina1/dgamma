module DGamma.Section3Context

import DGamma.Unified

%default total

||| An endomap at one more observation, with its already chosen restriction.
||| Storing the restriction makes truncation exact without function extensionality.
public export
record MapRefinement {lo, hi, code : Type} (cut : hi -> lo)
                     (runOld : code -> lo -> lo) where
  constructor RefineMap
  oldMap : code
  runNew : hi -> hi
  0 mapCommutes : (x : hi) -> cut (runNew x) = runOld oldMap (cut x)

||| One adjacent pair of observations, used to compute the types by ordinary
||| Nat recursion rather than by a negative recursive type declaration.
public export
record Cut (sigma : Type) where
  constructor MkCut
  0 Lo : Type
  0 CodesLo : Type
  restrict : (Lo, CodesLo, sigma) -> Lo
  act : CodesLo -> Lo -> Lo

public export
0 Refined : (cut : Cut sigma) -> Type
Refined cut = MapRefinement (restrict cut) (act cut)

public export
nextCut : {0 sigma : Type} -> Cut sigma -> Cut sigma
nextCut {sigma} cut = MkCut (Lo cut, CodesLo cut, sigma) (Refined cut)
  (\(child, acc, outer) => (restrict cut child, oldMap acc, outer))
  runNew

public export
cuts : Nat -> (0 sigma : Type) -> Cut sigma
cuts Z sigma = MkCut () () (\_ => ()) (\_ => id)
cuts (S n) sigma = nextCut (cuts n sigma)

||| Depth zero sees nothing. Each successor sees the outer coeffects and one
||| more layer of current state and accumulator. Unlike towerLower, `cutAt`
||| forgets the deepest observation, not the outer layer.
public export
0 ContextAt : Nat -> Type -> Type
ContextAt n sigma = Lo (cuts n sigma)

public export
0 EndoAt : Nat -> Type -> Type
EndoAt n sigma = CodesLo (cuts n sigma)

public export
cutAt : {0 sigma : Type} -> (n : Nat) -> ContextAt (S n) sigma -> ContextAt n sigma
cutAt {sigma} n = restrict (cuts n sigma)

public export
runAt : {0 sigma : Type} -> (n : Nat) -> EndoAt n sigma ->
        ContextAt n sigma -> ContextAt n sigma
runAt {sigma} n = act (cuts n sigma)

public export
cutEndo : {0 sigma : Type} -> (n : Nat) -> EndoAt (S n) sigma -> EndoAt n sigma
cutEndo {sigma} n = oldMap {cut = restrict (cuts n sigma)}

public export
0 applyCut : {0 sigma : Type} -> (n : Nat) -> (f : EndoAt (S n) sigma) ->
  (x : ContextAt (S n) sigma) ->
  cutAt {sigma} n (runAt {sigma} (S n) f x) =
  runAt {sigma} n (cutEndo {sigma} n f) (cutAt {sigma} n x)
applyCut {sigma} n f = mapCommutes {cut = restrict (cuts n sigma)} f

||| Guarded reading of Definition 32 (31). The coherence fields are erased.
public export
record GammaInfinity (sigma : Type) where
  constructor MkGammaInfinity
  contextAt : (n : Nat) -> ContextAt n sigma
  0 contextCommutes : (n : Nat) ->
    cutAt {sigma} n (contextAt (S n)) = contextAt n

public export
record LimitEndo (sigma : Type) where
  constructor MkLimitEndo
  endoAt : (n : Nat) -> EndoAt n sigma
  0 endoCommutes : (n : Nat) -> cutEndo {sigma} n (endoAt (S n)) = endoAt n

public export
applyEndo : LimitEndo sigma -> GammaInfinity sigma -> GammaInfinity sigma
applyEndo {sigma} f x = MkGammaInfinity
  (\n => runAt {sigma} n (endoAt f n) (contextAt x n))
  (\n => trans (applyCut {sigma} n (endoAt f (S n)) (contextAt x (S n)))
    (rewrite endoCommutes f n in rewrite contextCommutes x n in Refl))

public export
gammaCurrent : GammaInfinity sigma -> GammaInfinity sigma
gammaCurrent {sigma} x = MkGammaInfinity
  (\n => fst (contextAt x (S n)))
  (\n => currentCut n (contextAt x (S (S n))) (contextAt x (S n))
      (contextCommutes x (S n)))
  where
  0 currentCut : (n : Nat) -> (hi : ContextAt (S (S n)) sigma) ->
    (lo : ContextAt (S n) sigma) -> cutAt {sigma} (S n) hi = lo ->
    cutAt {sigma} n (fst hi) = fst lo
  currentCut n (child, acc, outer) lo same = cong fst same

public export
gammaAccumulator : GammaInfinity sigma -> LimitEndo sigma
gammaAccumulator {sigma} x = MkLimitEndo
  (\n => fst (snd (contextAt x (S n))))
  (\n => accumulatorCut n (contextAt x (S (S n))) (contextAt x (S n))
      (contextCommutes x (S n)))
  where
  0 accumulatorCut : (n : Nat) -> (hi : ContextAt (S (S n)) sigma) ->
    (lo : ContextAt (S n) sigma) -> cutAt {sigma} (S n) hi = lo ->
    cutEndo {sigma} n (fst (snd hi)) = fst (snd lo)
  accumulatorCut n (child, acc, outer) lo same = cong (fst . snd) same

||| The accumulator projection as an actual endomap on the unbounded carrier.
public export
gammaUndo : GammaInfinity sigma -> GammaInfinity sigma -> GammaInfinity sigma
gammaUndo x = applyEndo (gammaAccumulator x)

public export
gammaCoeffects : GammaInfinity sigma -> sigma
gammaCoeffects x = snd (snd (contextAt x 1))

public export
0 coeffectsAt : {0 sigma : Type} -> (x : GammaInfinity sigma) -> (n : Nat) ->
  snd (snd (contextAt x (S n))) = gammaCoeffects x
coeffectsAt x Z = Refl
coeffectsAt {sigma} x (S n) = trans
  (keepsCoeffects n (contextAt x (S (S n))) (contextAt x (S n))
    (contextCommutes x (S n))) (coeffectsAt x n)
  where
  0 keepsCoeffects : (n : Nat) -> (hi : ContextAt (S (S n)) sigma) ->
    (lo : ContextAt (S n) sigma) -> cutAt {sigma} (S n) hi = lo ->
    snd (snd hi) = snd (snd lo)
  keepsCoeffects n (child, acc, outer) lo same = cong (snd . snd) same

||| Constructor for the guarded triple. Unlike the printed equation the
||| accumulator is a coherent family of maps, not an unrestricted function.
public export
packGamma : GammaInfinity sigma -> LimitEndo sigma -> sigma -> GammaInfinity sigma
packGamma {sigma} child acc outer = MkGammaInfinity layer law
  where
  layer : (n : Nat) -> ContextAt n sigma
  layer Z = ()
  layer (S n) = (contextAt child n, endoAt acc n, outer)

  0 law : (n : Nat) -> cutAt {sigma} n (layer (S n)) = layer n
  law Z = Refl
  law (S n) = rewrite contextCommutes child n in rewrite endoCommutes acc n in Refl

||| Equality of finite observations (no equality axiom for functions).
public export
0 ContextPointwise : GammaInfinity sigma -> GammaInfinity sigma -> Type
ContextPointwise x y = (n : Nat) -> contextAt x n = contextAt y n

public export
0 unpackPackCurrent : (child : GammaInfinity sigma) ->
  (acc : LimitEndo sigma) -> (outer : sigma) ->
  ContextPointwise (gammaCurrent (packGamma child acc outer)) child
unpackPackCurrent child acc outer n = Refl

public export
0 unpackPackAccumulator : (child : GammaInfinity sigma) ->
  (acc : LimitEndo sigma) -> (outer : sigma) -> (n : Nat) ->
  endoAt (gammaAccumulator (packGamma child acc outer)) n = endoAt acc n
unpackPackAccumulator child acc outer n = Refl

public export
0 unpackPackCoeffects : (child : GammaInfinity sigma) ->
  (acc : LimitEndo sigma) -> (outer : sigma) -> gammaCoeffects (packGamma child acc outer) = outer
unpackPackCoeffects child acc outer = Refl

public export
0 packUnpack : (x : GammaInfinity sigma) ->
  ContextPointwise (packGamma (gammaCurrent x) (gammaAccumulator x) (gammaCoeffects x)) x
packUnpack x Z = unitUnique (contextAt x Z)
  where
  0 unitUnique : (u : ()) -> () = u
  unitUnique () = Refl
packUnpack {sigma} x (S n) = rebuild n (contextAt x (S n)) (coeffectsAt x n)
  where
  0 rebuild : (n : Nat) -> (v : ContextAt (S n) sigma) ->
    snd (snd v) = gammaCoeffects x ->
    (fst v, fst (snd v), gammaCoeffects x) = v
  rebuild n (child, acc, outer) same = cong (\s => (child, acc, s)) (sym same)

mutual
  public export
  idAt : {0 sigma : Type} -> (n : Nat) -> EndoAt n sigma
  idAt Z = ()
  idAt {sigma} (S n) = RefineMap (idAt {sigma} n) id
    (\x => sym (runIdAt {sigma} n (cutAt {sigma} n x)))

  public export
  0 runIdAt : {0 sigma : Type} -> (n : Nat) -> (x : ContextAt n sigma) ->
    runAt {sigma} n (idAt {sigma} n) x = x
  runIdAt Z x = Refl
  runIdAt (S n) x = Refl

mutual
  public export
  composeAt : {0 sigma : Type} -> (n : Nat) -> EndoAt n sigma -> EndoAt n sigma -> EndoAt n sigma
  composeAt Z f g = ()
  composeAt {sigma} (S n) f g =
    RefineMap (composeAt {sigma} n (cutEndo {sigma} n f) (cutEndo {sigma} n g))
      (runAt {sigma} (S n) f . runAt {sigma} (S n) g) law
    where
    0 law : (x : ContextAt (S n) sigma) ->
      cutAt {sigma} n (runAt {sigma} (S n) f (runAt {sigma} (S n) g x)) =
      runAt {sigma} n (composeAt {sigma} n (cutEndo {sigma} n f) (cutEndo {sigma} n g))
        (cutAt {sigma} n x)
    law x = trans (applyCut {sigma} n f (runAt {sigma} (S n) g x))
      (trans (cong (runAt {sigma} n (cutEndo {sigma} n f)) (applyCut {sigma} n g x))
        (sym (runComposeAt {sigma} n (cutEndo {sigma} n f) (cutEndo {sigma} n g)
          (cutAt {sigma} n x))))

  public export
  0 runComposeAt : {0 sigma : Type} -> (n : Nat) -> (f, g : EndoAt n sigma) ->
    (x : ContextAt n sigma) -> runAt {sigma} n (composeAt {sigma} n f g) x =
    runAt {sigma} n f (runAt {sigma} n g x)
  runComposeAt Z () () x = Refl
  runComposeAt (S n) f g x = Refl

public export
identityEndo : {0 sigma : Type} -> LimitEndo sigma
identityEndo {sigma} = MkLimitEndo (idAt {sigma}) (\n => Refl)

public export
composeEndo : LimitEndo sigma -> LimitEndo sigma -> LimitEndo sigma
composeEndo {sigma} f g = MkLimitEndo
  (\n => composeAt {sigma} n (endoAt f n) (endoAt g n))
  (\n => rewrite endoCommutes f n in rewrite endoCommutes g n in Refl)

||| A context with the given coeffects at every level and no accumulated work.
public export
emptyGamma : sigma -> GammaInfinity sigma
emptyGamma {sigma} outer = MkGammaInfinity layer law
  where
  layer : (n : Nat) -> ContextAt n sigma
  layer Z = ()
  layer (S n) = (layer n, idAt {sigma} n, outer)

  0 law : (n : Nat) -> cutAt {sigma} n (layer (S n)) = layer n
  law Z = Refl
  law (S n) = rewrite law n in Refl

||| Why the obvious limit over `towerLower` is not used: taking the current
||| projection of its shifted family would give the original family back.
public export
0 towerLowerIsAlreadyCurrent : {0 base, sigma : Type} ->
  (level : (n : Nat) -> ContextTower n base sigma) ->
  ((n : Nat) -> towerLower {n} {base} {coeffects = sigma} (level (S n)) = level n) ->
  (n : Nat) -> level n = towerLower {n} {base} {coeffects = sigma} (level (S n))
towerLowerIsAlreadyCurrent level coherent n = sym (coherent n)

||| No inhabited full-arrow model of (31) with Bool coeffects in total Types.
||| Even the two beta laws alone would allow a diagonal accumulator that
||| negates the coeffect observed by applying the accumulator to its own code.
public export
0 noUnrestrictedFold : {0 state : Type} -> (seed : state) ->
  (pack : state -> (state -> state) -> Bool -> state) ->
  (acc : state -> state -> state) -> (outer : state -> Bool) ->
  ((x : state) -> (f : state -> state) -> (b : Bool) ->
    (probe : state) -> acc (pack x f b) probe = f probe) ->
  ((x : state) -> (f : state -> state) -> (b : Bool) -> outer (pack x f b) = b) -> Void
noUnrestrictedFold seed pack acc outer betaAcc betaOuter =
  notFixed (outer (acc code code))
    (trans (cong outer (betaAcc seed diagonal False code))
      (betaOuter seed id (not (outer (acc code code)))))
  where
  diagonal : state -> state
  diagonal x = pack seed id (not (outer (acc x x)))

  code : state
  code = pack seed diagonal False

  0 notFixed : (b : Bool) -> b = not b -> Void
  notFixed False Refl impossible
  notFixed True Refl impossible
