module DGamma.Section3MediatedReach

import Decidable.Equality
import DGamma.Core
import DGamma.Coeffects
import DGamma.Unified
import DGamma.Section3Branching
import DGamma.Section3KeyedRespect
import DGamma.Section3Mediated

%default total

||| Successful applications preserve a relation between source and destination.
||| Failure makes no assertion about an endpoint.
public export
Sends : {s : Type} -> (s -> s -> Type) -> PartialMap s -> Type
Sends {s} rel f = (x, y : s) -> f x = Just y -> rel x y

public export
0 sendsCompose : {s : Type} -> (rel : s -> s -> Type) ->
  ({0 x, y, z : s} -> rel x y -> rel y z -> rel x z) ->
  (after, before : PartialMap s) -> Sends rel after -> Sends rel before ->
  Sends rel (partialCompose after before)
sendsCompose rel trans after before hf hg x z ran with (before x) proof step
  sendsCompose rel trans after before hf hg x z Refl | Nothing impossible
  sendsCompose rel trans after before hf hg x z ran | Just y =
    trans (hg x y step) (hf y z ran)

public export
record EffectSends {s : Type} (rel : s -> s -> Type) (eff : PartialEffFn s) where
  constructor MkEffectSends
  0 sendsForward : Sends rel (\x => forwardResult (eff x))
  0 sendsUndo : (origin : s) -> Sends rel (undoResult (eff origin))

0 sendsIdentity : {s : Type} -> (rel : s -> s -> Type) -> ((x : s) -> rel x x) ->
  Sends rel DGamma.Unified.partialIdentity
sendsIdentity rel rr x x Refl = rr x

0 sendBranch : {s : Type} -> (rel : s -> s -> Type) ->
  ({0 x, y, z : s} -> rel x y -> rel y z -> rel x z) ->
  (head : OutcomeEff s o) -> EffectSends rel (\x => forgetOutcome (head x)) ->
  (cont : o -> PartialEffFn s) -> ((b : o) -> EffectSends rel (cont b)) ->
  EffectSends rel (\x => branch cont (head x))
sendBranch {s} rel trans head h cont cs = MkEffectSends
  (\x,z,ran => fwd x z (head x) Refl ran)
  (\origin,x,z,ran => undo origin (head origin) Refl x z ran)
  where
  0 advance : (u : PartialMap s) -> (r : Maybe (s, PartialMap s)) -> (z : s) ->
    forwardResult (attachUndo u r) = Just z -> forwardResult r = Just z
  advance u Nothing z Refl impossible
  advance u (Just (y,v)) z ran = ran

  0 fwd : (x,z : s) -> (r : Maybe (s, PartialMap s, o)) -> head x = r ->
    forwardResult (branch cont r) = Just z -> rel x z
  fwd x z Nothing read Refl impossible
  fwd x z (Just (y,u,b)) read ran = trans
    (sendsForward h x y (rewrite read in Refl))
    (sendsForward (cs b) y z (advance u (cont b y) z ran))

  0 restUndo : (origin, y : s) -> (u : PartialMap s) -> (b : o) ->
    head origin = Just (y,u,b) -> (r : Maybe (s, PartialMap s)) -> cont b y = r ->
    Sends rel (undoResult (attachUndo u r))
  restUndo origin y u b read Nothing tailRead x z Refl impossible
  restUndo origin y u b read (Just (final,v)) tailRead x z ran = sendsCompose rel trans u v
    (replace {p = \r => Sends rel (undoResult (forgetOutcome r))} read (sendsUndo h origin))
    (replace {p = \r => Sends rel (undoResult r)} tailRead (sendsUndo (cs b) y)) x z ran

  0 undo : (origin : s) -> (r : Maybe (s, PartialMap s, o)) -> head origin = r ->
    Sends rel (undoResult (branch cont r))
  undo origin Nothing read x z Refl impossible
  undo origin (Just (y,u,b)) read x z ran = restUndo origin y u b read (cont b y) Refl x z ran

0 sendsVia : {s : Type} -> (rel : s -> s -> Type) ->
  (f, f' : PartialEffFn s) -> ((x : s) -> f x = f' x) ->
  EffectSends rel f' -> EffectSends rel f
sendsVia rel f f' same witness = MkEffectSends
  (\x,y,ran => sendsForward witness x y (replace {p = \r => forwardResult r = Just y} (same x) ran))
  (\origin,x,y,ran => sendsUndo witness origin x y
    (replace {p = \r => undoResult r x = Just y} (same origin) ran))

||| A forward run has a word of stage applications *at the given origin*.
||| It need not be a single origin-independent word (the continuation can branch).
||| A yielded inverse runs the particular inverses chosen in reverse order.
public export
0 mediatedSends : {key : Type} -> {value : key -> Type} -> (keyEq : DecEq key) ->
  (suite : KeyedOperationSuite key value) -> (p : Mediated suite) ->
  (rel : CoeffectContext key value -> CoeffectContext key value -> Type) ->
  ((x : CoeffectContext key value) -> rel x x) ->
  ({0 x, y, z : CoeffectContext key value} -> rel x y -> rel y z -> rel x z) ->
  ((op : KeyOpCode suite) -> (arg : KeyArgument suite op) -> Occurs suite op p ->
    EffectSends rel (\x => forgetOutcome (observe keyEq suite op arg x))) ->
  EffectSends rel (runMediated @{keyEq} suite p)
mediatedSends keyEq suite Done rel rr trans laws =
  MkEffectSends (sendsIdentity rel rr) (\_ => sendsIdentity rel rr)
mediatedSends keyEq suite (Stage op arg rest) rel rr trans laws =
  sendsVia rel _ _ (mediatedBranch keyEq suite op arg rest)
    (sendBranch rel trans (observe keyEq suite op arg) (laws op arg OccursHere)
      (\b => runMediated @{keyEq} suite (rest b))
      (\b => mediatedSends keyEq suite (rest b) rel rr trans
        (\next, arg', occurs => laws next arg' (OccursLater b occurs))))

public export
0 sendsGenerator : {s : Type} -> (rel : s -> s -> Type) -> (eff : PartialEffFn s) ->
  EffectSends rel eff -> (g : PartialEffGenerator s eff) -> Sends rel (partialEffGeneratorMap g)
sendsGenerator rel eff law PartialEffForward x y ran = sendsForward law x y
  (trans (sym (generatorForward eff x)) ran)
sendsGenerator rel eff law (PartialEffYielded origin) x y ran = sendsUndo law origin x y
  (trans (sym (generatorUndo eff origin x)) ran)

public export
0 sendsTransformation : {s : Type} -> (rel : s -> s -> Type) ->
  ((x : s) -> rel x x) -> ({0 x, y, z : s} -> rel x y -> rel y z -> rel x z) ->
  (eff : PartialEffFn s) -> ((g : PartialEffGenerator s eff) -> Sends rel (partialEffGeneratorMap g)) ->
  (t : PartialEffTransformation s eff) -> Sends rel (runPartialEffTransformation t)
sendsTransformation rel rr trans eff gens PartialEffIdentityT = sendsIdentity rel rr
sendsTransformation rel rr trans eff gens (PartialEffGeneratorT g) = gens g
sendsTransformation rel rr trans eff gens (PartialEffComposeT after before) =
  sendsCompose rel trans _ _ (sendsTransformation rel rr trans eff gens after)
    (sendsTransformation rel rr trans eff gens before)
