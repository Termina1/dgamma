module DGamma.CP5Def19OwnedIterations

import DGamma.Effects
import Data.List.Elem
import Data.Nat

%default total

||| Undropped, typed owned rows. A frame retains all other state, e.g. keys
||| and controls not mutated by either iterator. Equality of Gamma below is
||| Idris equality, not a quotient by a projection.
public export
data Rows : List Type -> Type where
  NoRows : Rows []
  AddRow : row -> Rows rest -> Rows (row :: rest)

public export
data Slot : Type -> List Type -> Type where
  AtHead : Slot row (row :: rest)
  AtTail : Slot row rest -> Slot row (other :: rest)

public export
data Separate : Slot a rows -> Slot b rows -> Type where
  HeadTail : Separate AtHead (AtTail right)
  TailHead : Separate (AtTail left) AtHead
  TailTail : Separate left right -> Separate (AtTail left) (AtTail right)

public export
getRow : Slot row rows -> Rows rows -> row
getRow AtHead (AddRow value _) = value
getRow (AtTail slot) (AddRow _ tail) = getRow slot tail

public export
editRow : Slot row rows -> (row -> row) -> Rows rows -> Rows rows
editRow AtHead update (AddRow head tail) = AddRow (update head) tail
editRow (AtTail slot) update (AddRow head tail) = AddRow head (editRow slot update tail)

0 otherRow : (left : Slot a rows) -> (right : Slot b rows) -> Separate left right ->
  (g : b -> b) -> (r : Rows rows) -> getRow left (editRow right g r) = getRow left r
otherRow AtHead (AtTail _) HeadTail g (AddRow head tail) = Refl
otherRow (AtTail _) AtHead TailHead g (AddRow head tail) = Refl
otherRow (AtTail left) (AtTail right) (TailTail different) g (AddRow head tail) =
  otherRow left right different g tail

0 separateSym : (left : Slot a rows) -> (right : Slot b rows) ->
  Separate left right -> Separate right left
separateSym AtHead (AtTail _) HeadTail = TailHead
separateSym (AtTail _) AtHead TailHead = HeadTail
separateSym (AtTail l) (AtTail r) (TailTail different) = TailTail (separateSym l r different)

0 editCommutes : (left : Slot a rows) -> (right : Slot b rows) -> Separate left right ->
  (f : a -> a) -> (g : b -> b) -> (r : Rows rows) ->
  editRow left f (editRow right g r) = editRow right g (editRow left f r)
editCommutes AtHead (AtTail _) HeadTail f g (AddRow head tail) = Refl
editCommutes (AtTail _) AtHead TailHead f g (AddRow head tail) = Refl
editCommutes (AtTail left) (AtTail right) (TailTail different) f g (AddRow head tail) =
  cong (AddRow head) (editCommutes left right different f g tail)

0 editIdentity : (slot : Slot row rows) -> (r : Rows rows) -> editRow slot Prelude.id r = r
editIdentity AtHead (AddRow head tail) = Refl
editIdentity (AtTail slot) (AddRow head tail) = cong (AddRow head) (editIdentity slot tail)

0 editCompose : (slot : Slot row rows) -> (f, g : row -> row) -> (r : Rows rows) ->
  editRow slot f (editRow slot g r) = editRow slot (f . g) r
editCompose AtHead f g (AddRow head tail) = Refl
editCompose (AtTail slot) f g (AddRow head tail) = cong (AddRow head) (editCompose slot f g tail)

public export
record FullGamma (world, frame : Type) (rows : List Type) where
  constructor FullState
  ambient : world
  owned : Rows rows
  untouched : frame

public export
power : Nat -> (w -> w) -> w -> w
power Z _ w = w
power (S n) tick w = tick (power n tick w)

0 composePower : (n, m : Nat) -> (tick : w -> w) -> (x : w) ->
  power n tick (power m tick x) = power (n + m) tick x
composePower Z m tick x = Refl
composePower (S n) m tick x = cong tick (composePower n m tick x)

||| A finite host iterator whose actual continuation is the remaining
||| program and whose registration request is a fixed tag. The inverse may
||| save the entire own row from the application origin.
public export
record OwnedIteration (row : Type) where
  constructor OwnedStep
  registration : Maybe Nat
  forwardPower : Nat
  inversePower : Nat
  forwardRow : row -> row
  inverseRow : row -> row -> row

record Motion (row : Type) where
  constructor Move
  exponent : Nat
  rowMotion : row -> row

forward : OwnedIteration row -> Motion row
forward step = Move (forwardPower step) (forwardRow step)

inverse : OwnedIteration row -> row -> Motion row
inverse step observed = Move (inversePower step) (inverseRow step observed)

applyMotion : (tick : world -> world) -> Slot row rows -> Motion row ->
  FullGamma world frame rows -> FullGamma world frame rows
applyMotion tick slot motion (FullState w r frame) =
  FullState (power (exponent motion) tick w) (editRow slot (rowMotion motion) r) frame

||| Each tail of these finite, always-successful programs is reached by
||| continuing its predecessor. Membership retains the exact stage; distinct
||| copies of an equal stage generate the same maps.
public export
data OwnedWord : {world, frame : Type} -> {row : Type} -> {rows : List Type} ->
  Slot row rows -> List (OwnedIteration row) -> Type where
  OwnedIdentity : {slot : Slot row rows} -> {0 program : List (OwnedIteration row)} ->
    OwnedWord {world} {frame} slot program
  OwnedForward : {slot : Slot row rows} -> {0 program : List (OwnedIteration row)} ->
    {stage : OwnedIteration row} -> (0 at : Elem stage program) -> OwnedWord {world} {frame} slot program
  OwnedInverse : {slot : Slot row rows} -> {0 program : List (OwnedIteration row)} ->
    {stage : OwnedIteration row} -> (0 at : Elem stage program) -> FullGamma world frame rows -> OwnedWord {world} {frame} slot program
  OwnedCompose : {slot : Slot row rows} -> {0 program : List (OwnedIteration row)} ->
    OwnedWord {world} {frame} slot program -> OwnedWord {world} {frame} slot program -> OwnedWord {world} {frame} slot program

normalize : {slot : Slot row rows} -> OwnedWord {world} {frame} slot program -> Motion row
normalize OwnedIdentity = Move Z id
normalize (OwnedForward {stage} _) = forward stage
normalize (OwnedInverse {slot} {stage} _ origin) = inverse stage (getRow slot (owned origin))
normalize (OwnedCompose g f) = Move (exponent (normalize g) + exponent (normalize f))
  (rowMotion (normalize g) . rowMotion (normalize f))

public export
runOwned : (tick : world -> world) -> {slot : Slot row rows} -> OwnedWord {world} {frame} slot program ->
  FullGamma world frame rows -> FullGamma world frame rows
runOwned tick {slot} word = applyMotion tick slot (normalize word)

||| Normalization is the actual composition of the generators of (54), not
||| a weaker choice of which transformations to quantify over.
public export
0 runOwnedCompose : (tick : world -> world) -> {slot : Slot row rows} ->
  (g, f : OwnedWord {world} {frame} slot program) -> (s : FullGamma world frame rows) ->
  runOwned tick (OwnedCompose g f) s = runOwned tick g (runOwned tick f s)
runOwnedCompose tick {slot} g f (FullState w r frame) =
  sym (cong2 (\a, b => FullState a b frame)
    (composePower (exponent (normalize g)) (exponent (normalize f)) tick w)
    (editCompose slot (rowMotion (normalize g)) (rowMotion (normalize f)) r))

public export
0 runOwnedIdentity : (tick : world -> world) -> (slot : Slot row rows) ->
  (program : List (OwnedIteration row)) -> (s : FullGamma world frame rows) ->
  runOwned tick (OwnedIdentity {slot} {program}) s = s
runOwnedIdentity tick slot program (FullState w r frame) = cong (\rs => FullState w rs frame) (editIdentity slot r)

||| Definition 19 (18), in the full Gamma including its ambient field. Both
||| actors may write ambient state: each generator uses a power of the same
||| ambient map, not necessarily the identity.
public export
0 exactOwnedMonoids : (tick : world -> world) -> (left : Slot a rows) -> (right : Slot b rows) ->
  Separate left right -> (f : OwnedWord {world} {frame} left p) -> (g : OwnedWord {world} {frame} right q) ->
  (s : FullGamma world frame rows) ->
  runOwned tick f (runOwned tick g s) = runOwned tick g (runOwned tick f s)
exactOwnedMonoids tick left right distinct f g (FullState w r frame) =
  cong2 (\a, b => FullState a b frame)
    (trans (composePower (exponent (normalize f)) (exponent (normalize g)) tick w)
      (trans (cong (\n => power n tick w) (plusCommutative (exponent (normalize f)) (exponent (normalize g))))
        (sym (composePower (exponent (normalize g)) (exponent (normalize f)) tick w))))
    (editCommutes left right distinct (rowMotion (normalize f)) (rowMotion (normalize g)) r)

||| Both orientations of Definition 19 (19) are obtained by using this
||| lemma with the corresponding orientation of Separate. The inverse
||| equality is at every independent probe, not just its application origin.
public export
0 exactOwnedYield : (tick : world -> world) -> (left : Slot a rows) -> (right : Slot b rows) ->
  Separate left right -> {stage : OwnedIteration a} -> (at : Elem stage p) ->
  (foreign : OwnedWord {world} {frame} right q) -> (origin, probe : FullGamma world frame rows) ->
  runOwned tick (OwnedInverse {slot = left} at (runOwned tick foreign origin)) probe =
  runOwned tick (OwnedInverse {slot = left} at origin) probe
exactOwnedYield tick left right distinct at foreign (FullState w r frame) probe =
  cong (\row => applyMotion tick left (inverse stage row) probe)
    (otherRow left right distinct (rowMotion (normalize foreign)) r)

||| The full pairwise premise used at a pair of finite native programs.
||| Tags and continuations are fixed by the selected program cell.
public export
record ExactOwnedIndependent {world, frame : Type} {rows : List Type} {a, b : Type}
  (tick : world -> world) (left : Slot a rows) (right : Slot b rows)
  (p : List (OwnedIteration a)) (q : List (OwnedIteration b)) where
  constructor MkExactOwnedIndependent
  0 exactCommute : (f : OwnedWord {world} {frame} left p) -> (g : OwnedWord {world} {frame} right q) ->
    (s : FullGamma world frame rows) -> runOwned tick f (runOwned tick g s) = runOwned tick g (runOwned tick f s)
  0 exactLeftStable : {stage : OwnedIteration a} -> (at : Elem stage p) ->
    (g : OwnedWord {world} {frame} right q) -> (s, x : FullGamma world frame rows) ->
    runOwned tick (OwnedInverse {slot = left} at (runOwned tick g s)) x = runOwned tick (OwnedInverse {slot = left} at s) x
  0 exactRightStable : {stage : OwnedIteration b} -> (at : Elem stage q) ->
    (f : OwnedWord {world} {frame} left p) -> (s, x : FullGamma world frame rows) ->
    runOwned tick (OwnedInverse {slot = right} at (runOwned tick f s)) x = runOwned tick (OwnedInverse {slot = right} at s) x

public export
0 separateOwnedIndependent : {world, frame : Type} -> (tick : world -> world) ->
  (left : Slot a rows) -> (right : Slot b rows) -> Separate left right ->
  (p : List (OwnedIteration a)) -> (q : List (OwnedIteration b)) ->
  ExactOwnedIndependent {frame} tick left right p q
separateOwnedIndependent tick left right distinct p q = MkExactOwnedIndependent
  (exactOwnedMonoids tick left right distinct)
  (exactOwnedYield tick left right distinct)
  (exactOwnedYield tick right left (separateSym left right distinct))

||| A terminal iteration is exactly an ordinary total effect (Definition
||| 51, lines 1541–1544). Connect our typed program monoid to Section 3's
||| existing formulation of literal Definition 19.
public export
singletonEff : (tick : world -> world) -> Slot row rows -> OwnedIteration row ->
  EffFn (FullGamma world frame rows)
singletonEff tick slot stage origin =
  (applyMotion tick slot (forward stage) origin,
   applyMotion tick slot (inverse stage (getRow slot (owned origin))))

0 restoreRow : (slot : Slot row rows) -> (f : row -> row) -> (undo : row -> row -> row) ->
  ((old : row) -> undo old (f old) = old) -> (r : Rows rows) ->
  editRow slot (undo (getRow slot r)) (editRow slot f r) = r
restoreRow AtHead f undo law (AddRow head tail) = cong (\own => AddRow own tail) (law head)
restoreRow (AtTail slot) f undo law (AddRow head tail) =
  cong (AddRow head) (restoreRow slot f undo law tail)

||| When its two local halves recover, the same full-state effect is also
||| witnessed exactly, including all of the owned rows and the frame.
public export
0 singletonRecovers : (tick : world -> world) -> (slot : Slot row rows) -> (step : OwnedIteration row) ->
  ((w : world) -> power (inversePower step) tick (power (forwardPower step) tick w) = w) ->
  ((r : row) -> inverseRow step r (forwardRow step r) = r) ->
  (s : FullGamma world frame rows) -> snd (singletonEff tick slot step s) (fst (singletonEff tick slot step s)) = s
singletonRecovers tick slot step undoWorld undoRow (FullState w rs frame) = cong2 (\a, b => FullState a b frame)
  (undoWorld w) (restoreRow slot (forwardRow step) (inverseRow step) undoRow rs)

wordFor : (tick : world -> world) -> (slot : Slot row rows) -> (stage : OwnedIteration row) ->
  Transformation (FullGamma world frame rows) (singletonEff tick slot stage) ->
  OwnedWord {world} {frame} slot [stage]
wordFor tick slot stage IdentityT = OwnedIdentity
wordFor tick slot stage (GeneratorT ForwardGenerator) = OwnedForward Here
wordFor tick slot stage (GeneratorT (YieldedGenerator origin)) = OwnedInverse Here origin
wordFor tick slot stage (ComposeT g f) = OwnedCompose (wordFor tick slot stage g) (wordFor tick slot stage f)

0 wordRuns : (tick : world -> world) -> (slot : Slot row rows) -> (stage : OwnedIteration row) ->
  (t : Transformation (FullGamma world frame rows) (singletonEff tick slot stage)) ->
  (s : FullGamma world frame rows) -> runOwned tick (wordFor tick slot stage t) s = runTransformation t s
wordRuns tick slot stage IdentityT s = runOwnedIdentity tick slot [stage] s
wordRuns tick slot stage (GeneratorT ForwardGenerator) s = Refl
wordRuns tick slot stage (GeneratorT (YieldedGenerator origin)) s = Refl
wordRuns tick slot stage (ComposeT g f) s =
  trans (runOwnedCompose tick (wordFor tick slot stage g) (wordFor tick slot stage f) s)
    (trans (cong (runOwned tick (wordFor tick slot stage g)) (wordRuns tick slot stage f s))
      (wordRuns tick slot stage g (runTransformation f s)))

public export
0 exactSingletons : {world, frame : Type} -> (tick : world -> world) ->
  (left : Slot a rows) -> (right : Slot b rows) -> Separate left right ->
  (aStep : OwnedIteration a) -> (bStep : OwnedIteration b) ->
  Independent {state = FullGamma world frame rows} (singletonEff tick left aStep) (singletonEff tick right bStep)
exactSingletons {frame} tick left right distinct aStep bStep =
  MkIndependent commute stableLeft stableRight
  where
    0 commute : (f : Transformation (FullGamma world frame rows) (singletonEff tick left aStep)) ->
      (g : Transformation (FullGamma world frame rows) (singletonEff tick right bStep)) ->
      (s : FullGamma world frame rows) ->
      runTransformation f (runTransformation g s) = runTransformation g (runTransformation f s)
    commute f g s = rewrite sym (wordRuns tick right bStep g s) in
      rewrite sym (wordRuns tick left aStep f s) in
      trans (sym (wordRuns tick left aStep f (runOwned tick (wordFor tick right bStep g) s)))
        (trans (exactOwnedMonoids tick left right distinct (wordFor tick left aStep f) (wordFor tick right bStep g) s)
          (wordRuns tick right bStep g (runOwned tick (wordFor tick left aStep f) s)))

    0 stableLeft : (g : Transformation (FullGamma world frame rows) (singletonEff tick right bStep)) ->
      (s, x : FullGamma world frame rows) ->
      snd (singletonEff tick left aStep (runTransformation g s)) x = snd (singletonEff tick left aStep s) x
    stableLeft g s x = rewrite sym (wordRuns tick right bStep g s) in
      exactOwnedYield tick left right distinct (Here {xs = []}) (wordFor tick right bStep g) s x

    0 stableRight : (f : Transformation (FullGamma world frame rows) (singletonEff tick left aStep)) ->
      (s, x : FullGamma world frame rows) ->
      snd (singletonEff tick right bStep (runTransformation f s)) x = snd (singletonEff tick right bStep s) x
    stableRight f s x = rewrite sym (wordRuns tick left aStep f s) in
      exactOwnedYield tick right left (separateSym left right distinct) (Here {xs = []}) (wordFor tick left aStep f) s x

||| A paper generator is the forward half of the literal owned callback.
public export
0 runOwnedForward : (tick : world -> world) -> (slot : Slot row rows) ->
  {0 program : List (OwnedIteration row)} -> (stage : OwnedIteration row) -> (at : Elem stage program) ->
  (s : FullGamma world frame rows) ->
  runOwned tick (OwnedForward {slot} {stage} at) s = fst (singletonEff tick slot stage s)
runOwnedForward tick slot {program} stage at s = Refl

||| Yield origin and application input remain independent in Def. 17.
public export
0 runOwnedInverse : (tick : world -> world) -> (slot : Slot row rows) ->
  {0 program : List (OwnedIteration row)} -> (stage : OwnedIteration row) -> (at : Elem stage program) ->
  (origin, s : FullGamma world frame rows) ->
  runOwned tick (OwnedInverse {slot} {stage} at origin) s = snd (singletonEff tick slot stage origin) s
runOwnedInverse tick slot {program} stage at origin s = Refl

||| The local identity is an actual paper generator (with its actual
||| registration tag). Both halves are identities on the entire Γ.
public export
0 singletonIdleForward : (tick : world -> world) -> (slot : Slot row rows) -> (tag : Maybe Nat) ->
  (s : FullGamma world frame rows) ->
  fst (singletonEff tick slot (OwnedStep tag Z Z Prelude.id (\_ => Prelude.id)) s) = s
singletonIdleForward tick slot tag (FullState w rs frame) = cong (\out => FullState w out frame) (editIdentity slot rs)

public export
0 singletonIdleInverse : (tick : world -> world) -> (slot : Slot row rows) -> (tag : Maybe Nat) ->
  (origin, s : FullGamma world frame rows) ->
  snd (singletonEff tick slot (OwnedStep tag Z Z Prelude.id (\_ => Prelude.id)) origin) s = s
singletonIdleInverse tick slot tag origin (FullState w rs frame) = cong (\out => FullState w out frame) (editIdentity slot rs)
