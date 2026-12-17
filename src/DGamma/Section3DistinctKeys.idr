module DGamma.Section3DistinctKeys

import DGamma.Core
import DGamma.Coeffects
import DGamma.Unified
import Decidable.Equality

%default total

-- Prove the diagrams on ordered bindings: the erased uniqueness evidence is
-- not part of the table's observations. All executable lifts are unchanged.
0 replaceEntriesCommute : {key : Type} -> {value : key -> Type} ->
  DecEq key => (a, b : key) -> Not (a = b) ->
  (x : value a) -> (y : value b) -> (rows : List (Binding key value)) ->
  replaceEntries a x (replaceEntries b y rows) =
  replaceEntries b y (replaceEntries a x rows)
replaceEntriesCommute a b apart x y [] = Refl
replaceEntriesCommute a b apart x y (Bind k old :: rest)
  with (decEq a k) proof testA
  replaceEntriesCommute k b apart x y (Bind k old :: rest) | Yes Refl
    with (decEq b k)
    replaceEntriesCommute k k apart x y (Bind k old :: rest) | Yes Refl | Yes Refl =
      void (apart Refl)
    replaceEntriesCommute k b apart x y (Bind k old :: rest) | Yes Refl | No _ =
      rewrite testA in Refl
  replaceEntriesCommute a b apart x y (Bind k old :: rest) | No _
    with (decEq b k)
    replaceEntriesCommute a k apart x y (Bind k old :: rest) | No _ | Yes Refl =
      rewrite testA in Refl
    replaceEntriesCommute a b apart x y (Bind k old :: rest) | No _ | No _ =
      rewrite testA in
        cong (Bind k old ::) (replaceEntriesCommute a b apart x y rest)

||| The binding-list projection forgets only the erased uniqueness witness.
entryLift : {key : Type} -> {value : key -> Type} -> DecEq key =>
  (k : key) -> PartialMap (value k) -> PartialMap (List (Binding key value))
entryLift k local rows =
  map (\v => replaceEntries k v rows) (lookupEntries k rows >>= local)

0 entryLiftCommute : {key : Type} -> {value : key -> Type} ->
  DecEq key => (a, b : key) -> Not (a = b) ->
  (f : PartialMap (value a)) -> (g : PartialMap (value b)) ->
  (rows : List (Binding key value)) ->
  partialCompose (entryLift a f) (entryLift b g) rows =
  partialCompose (entryLift b g) (entryLift a f) rows
entryLiftCommute a b apart f g rows =
  square (lookupEntries a rows >>= f) (lookupEntries b rows >>= g) Refl Refl
  where
  0 square : (ax : Maybe (value a)) -> (by : Maybe (value b)) ->
    (lookupEntries a rows >>= f) = ax -> (lookupEntries b rows >>= g) = by ->
    partialCompose (entryLift a f) (entryLift b g) rows =
    partialCompose (entryLift b g) (entryLift a f) rows
  square Nothing Nothing fa gb = rewrite fa in rewrite gb in Refl
  square Nothing (Just y) fa gb =
    rewrite fa in rewrite gb in
    rewrite lookupReplaceOtherEntries a b apart y rows in
    rewrite fa in Refl
  square (Just x) Nothing fa gb =
    rewrite gb in rewrite fa in
    rewrite lookupReplaceOtherEntries b a (\eq => apart (sym eq)) x rows in
    rewrite gb in Refl
  square (Just x) (Just y) fa gb =
    rewrite fa in rewrite gb in
    rewrite lookupReplaceOtherEntries a b apart y rows in
    rewrite lookupReplaceOtherEntries b a (\eq => apart (sym eq)) x rows in
    rewrite fa in rewrite gb in
    cong Just (replaceEntriesCommute a b apart x y rows)

liftedView : {key : Type} -> {value : key -> Type} ->
  {table : CoeffectContext key value} -> {out : Type} ->
  LiftedOperationResult table out ->
  (CoeffectContext key value, PartialMap (CoeffectContext key value), out)
liftedView lifted = (liftedAfter lifted, liftedUndo lifted, liftedOutcome lifted)

localResult : {key : Type} -> {value : key -> Type} -> DecEq key =>
  (k : key) -> CoeffectOperation (value k) arg out -> arg ->
  CoeffectContext key value -> Maybe (value k, PartialMap (value k), out)
localResult k op arg table = lookupBinding k table >>= runOperation op arg

placeResult : {key : Type} -> {value : key -> Type} -> DecEq key =>
  (k : key) -> CoeffectContext key value -> (value k, PartialMap (value k), out) ->
  (CoeffectContext key value, PartialMap (CoeffectContext key value), out)
placeResult k table (next, undo, result) =
  (replaceBinding k next table, liftedInverse k undo, result)

0 liftOperationView : {key : Type} -> {value : key -> Type} ->
  {arg, out : Type} -> DecEq key =>
  (k : key) -> (op : CoeffectOperation (value k) arg out) -> (input : arg) ->
  (table : CoeffectContext key value) ->
  map DGamma.Section3DistinctKeys.liftedView (liftOperation k op input table) =
  map (placeResult k table) (localResult k op input table)
liftOperationView k op input table@(MkCoeffectContext rows unique)
  with (lookupBinding k table)
  liftOperationView k op input table@(MkCoeffectContext rows unique) | Nothing = Refl
  liftOperationView k op input table@(MkCoeffectContext rows unique) | Just old
    with (runOperation op input old)
    liftOperationView k op input table@(MkCoeffectContext rows unique) | Just old | Nothing =
      Refl
    liftOperationView k op input table@(MkCoeffectContext rows unique) | Just old |
      Just (next, undo, result) = Refl

forgetOutcome : (state, PartialMap state, out) -> (state, PartialMap state)
forgetOutcome (next, undo, _) = (next, undo)

0 dropLiftedOutcome : {key : Type} -> {value : key -> Type} ->
  {table : CoeffectContext key value} -> {out : Type} ->
  (observed : Maybe (LiftedOperationResult table out)) ->
  map (\lifted => (liftedAfter lifted, liftedUndo lifted)) observed =
  map DGamma.Section3DistinctKeys.forgetOutcome
    (map DGamma.Section3DistinctKeys.liftedView observed)
dropLiftedOutcome Nothing = Refl
dropLiftedOutcome (Just _) = Refl

0 keyedEffectView : {key : Type} -> {value : key -> Type} -> DecEq key =>
  (suite : KeyedOperationSuite key value) -> (op : KeyOpCode suite) ->
  (arg : KeyArgument suite op) -> (table : CoeffectContext key value) ->
  keyedPartialEff suite op arg table =
  map DGamma.Section3DistinctKeys.forgetOutcome
    (map (placeResult (operationKey suite op) table)
      (localResult (operationKey suite op) (localOperation suite op) arg table))
keyedEffectView suite op arg table =
  trans (dropLiftedOutcome (keyedApply suite op arg table))
    (cong (map forgetOutcome)
      (liftOperationView (operationKey suite op) (localOperation suite op) arg table))

0 inverseEntries : {key : Type} -> {value : key -> Type} -> DecEq key =>
  (k : key) -> (undo : PartialMap (value k)) -> (table : CoeffectContext key value) ->
  map CoeffectContext.bindings (liftedInverse k undo table) = entryLift k undo (bindings table)
inverseEntries k undo table@(MkCoeffectContext rows _) with (lookupEntries k rows)
  inverseEntries k undo table@(MkCoeffectContext rows _) | Nothing = Refl
  inverseEntries k undo table@(MkCoeffectContext rows _) | Just old with (undo old)
    inverseEntries k undo table@(MkCoeffectContext rows _) | Just old | Nothing = Refl
    inverseEntries k undo table@(MkCoeffectContext rows _) | Just old | Just next = Refl

selectUndo : Maybe (item, PartialMap item, out) -> PartialMap item
selectUndo Nothing = \_ => Nothing
selectUndo (Just (_, undo, _)) = undo

||| A generator at k is a partial value map; the transformation tree cannot
||| query or update any other key.
data EntryWord : (key : Type) -> (value : key -> Type) -> key -> Type where
  EntryIdentity : EntryWord key value k
  EntryGenerator : PartialMap (value k) -> EntryWord key value k
  EntryCompose : EntryWord key value k -> EntryWord key value k -> EntryWord key value k

runEntryWord : {key : Type} -> {value : key -> Type} -> DecEq key =>
  {k : key} -> EntryWord key value k -> PartialMap (List (Binding key value))
runEntryWord EntryIdentity = partialIdentity
runEntryWord {k} (EntryGenerator run) = entryLift k run
runEntryWord (EntryCompose outer inner) = partialCompose (runEntryWord outer) (runEntryWord inner)

entryGenerator : {key : Type} -> {value : key -> Type} -> DecEq key =>
  (suite : KeyedOperationSuite key value) -> (op : KeyOpCode suite) ->
  (arg : KeyArgument suite op) ->
  PartialEffGenerator (CoeffectContext key value) (keyedPartialEff suite op arg) ->
  PartialMap (value (operationKey suite op))
entryGenerator suite op arg PartialEffForward =
  \old => map Builtin.fst (runOperation (localOperation suite op) arg old)
entryGenerator suite op arg (PartialEffYielded origin) =
  selectUndo (localResult (operationKey suite op) (localOperation suite op) arg origin)

0 bindMap : {a, b, c : Type} ->
  (start : Maybe a) -> (run : a -> Maybe b) -> (view : b -> c) ->
  map view (start >>= run) = (start >>= \x => map view (run x))
bindMap Nothing run view = Refl
bindMap (Just _) run view = Refl

0 bindNothing : {a, b : Type} -> (start : Maybe a) ->
  (start >>= \_ => (the (Maybe b) Nothing)) = Nothing
bindNothing Nothing = Refl
bindNothing (Just _) = Refl

0 generatorEntries : {key : Type} -> {value : key -> Type} -> DecEq key =>
  (suite : KeyedOperationSuite key value) -> (op : KeyOpCode suite) ->
  (arg : KeyArgument suite op) ->
  (gen : PartialEffGenerator (CoeffectContext key value) (keyedPartialEff suite op arg)) ->
  (table : CoeffectContext key value) ->
  map CoeffectContext.bindings (partialEffGeneratorMap gen table) =
  entryLift (operationKey suite op) (entryGenerator suite op arg gen) (bindings table)
generatorEntries suite op arg PartialEffForward table@(MkCoeffectContext rows unique) =
  trans (project _ (keyedEffectView suite op arg table))
    (cong (map (\v => replaceEntries (operationKey suite op) v rows))
      (bindMap (lookupEntries (operationKey suite op) rows)
        (runOperation (localOperation suite op) arg) Builtin.fst))
  where
  0 project : (chosen : Maybe (value (operationKey suite op),
                  PartialMap (value (operationKey suite op)), KeyOutcome suite op)) ->
    keyedPartialEff suite op arg table =
      map DGamma.Section3DistinctKeys.forgetOutcome
        (map (placeResult (operationKey suite op) table) chosen) ->
    map CoeffectContext.bindings
      (partialEffGeneratorMap {eff = keyedPartialEff suite op arg} PartialEffForward table) =
    map (\v => replaceEntries (operationKey suite op) v rows) (map Builtin.fst chosen)
  project Nothing chosenAtTable = rewrite chosenAtTable in Refl
  project (Just (_, _, _)) chosenAtTable = rewrite chosenAtTable in Refl
generatorEntries suite op arg (PartialEffYielded origin) table =
  project _ (keyedEffectView suite op arg origin)
  where
  0 project : (chosen : Maybe (value (operationKey suite op),
                  PartialMap (value (operationKey suite op)), KeyOutcome suite op)) ->
    keyedPartialEff suite op arg origin =
      map DGamma.Section3DistinctKeys.forgetOutcome
        (map (placeResult (operationKey suite op) origin) chosen) ->
    map CoeffectContext.bindings
      (partialEffGeneratorMap {eff = keyedPartialEff suite op arg} (PartialEffYielded origin) table) =
    entryLift (operationKey suite op) (selectUndo chosen) (bindings table)
  project Nothing chosenAtOrigin =
    rewrite chosenAtOrigin in
    sym (trans (bindMap (lookupEntries (operationKey suite op) (bindings table))
      (selectUndo {out = KeyOutcome suite op} Nothing)
      (\v => replaceEntries (operationKey suite op) v (bindings table)))
      (bindNothing (lookupEntries (operationKey suite op) (bindings table))))
  project (Just (_, undo, _)) chosenAtOrigin =
    rewrite chosenAtOrigin in inverseEntries (operationKey suite op) undo table

0 composeProjection : {a, b : Type} -> (view : a -> b) ->
  (outer, inner : PartialMap a) -> (outerView, innerView : PartialMap b) ->
  ((x : a) -> map view (outer x) = outerView (view x)) ->
  ((x : a) -> map view (inner x) = innerView (view x)) ->
  (x : a) -> map view (partialCompose outer inner x) =
             partialCompose outerView innerView (view x)
composeProjection view outer inner outerView innerView outerOK innerOK x
  with (inner x) proof ran
  composeProjection view outer inner outerView innerView outerOK innerOK x | Nothing =
    rewrite sym (innerOK x) in rewrite ran in Refl
  composeProjection view outer inner outerView innerView outerOK innerOK x | Just y =
    rewrite sym (innerOK x) in rewrite ran in outerOK y

entryTransformation : {key : Type} -> {value : key -> Type} -> DecEq key =>
  (suite : KeyedOperationSuite key value) -> (op : KeyOpCode suite) ->
  (arg : KeyArgument suite op) ->
  PartialEffTransformation (CoeffectContext key value) (keyedPartialEff suite op arg) ->
  EntryWord key value (operationKey suite op)
entryTransformation suite op arg PartialEffIdentityT = EntryIdentity
entryTransformation suite op arg (PartialEffGeneratorT gen) = EntryGenerator (entryGenerator suite op arg gen)
entryTransformation suite op arg (PartialEffComposeT outer inner) =
  EntryCompose (entryTransformation suite op arg outer) (entryTransformation suite op arg inner)

0 transformationEntries : {key : Type} -> {value : key -> Type} -> DecEq key =>
  (suite : KeyedOperationSuite key value) -> (op : KeyOpCode suite) ->
  (arg : KeyArgument suite op) ->
  (t : PartialEffTransformation (CoeffectContext key value) (keyedPartialEff suite op arg)) ->
  (table : CoeffectContext key value) ->
  map CoeffectContext.bindings (runPartialEffTransformation t table) =
  runEntryWord (entryTransformation suite op arg t) (bindings table)
transformationEntries suite op arg PartialEffIdentityT table = Refl
transformationEntries suite op arg (PartialEffGeneratorT gen) table =
  generatorEntries suite op arg gen table
transformationEntries suite op arg (PartialEffComposeT outer inner) table =
  composeProjection CoeffectContext.bindings
    (runPartialEffTransformation outer) (runPartialEffTransformation inner)
    (runEntryWord (entryTransformation suite op arg outer))
    (runEntryWord (entryTransformation suite op arg inner))
    (transformationEntries suite op arg outer) (transformationEntries suite op arg inner) table

ExactCommute : {a : Type} -> PartialMap a -> PartialMap a -> Type
ExactCommute f g = (x : _) -> partialCompose f g x = partialCompose g f x

0 composeBind : {a : Type} -> (f, g : PartialMap a) -> (x : a) ->
  partialCompose f g x = (g x >>= f)
composeBind f g x with (g x)
  composeBind f g x | Nothing = Refl
  composeBind f g x | Just _ = Refl

0 bindAssoc : {a : Type} -> (m : Maybe a) -> (f, g : PartialMap a) ->
  (m >>= partialCompose f g) = ((m >>= g) >>= f)
bindAssoc Nothing f g = Refl
bindAssoc (Just x) f g = composeBind f g x

0 commuteIdentity : {a : Type} -> (g : PartialMap a) -> ExactCommute Unified.partialIdentity g
commuteIdentity g x = trans (composeBind partialIdentity g x) (bindUnit (g x))
  where
  0 bindUnit : (m : Maybe a) -> (m >>= Unified.partialIdentity) = m
  bindUnit Nothing = Refl
  bindUnit (Just _) = Refl

0 composeAssoc : {a : Type} -> (f, g, h : PartialMap a) -> (x : a) ->
  partialCompose (partialCompose f g) h x = partialCompose f (partialCompose g h) x
composeAssoc f g h x =
  trans (composeBind (partialCompose f g) h x)
    (trans (bindAssoc (h x) f g)
      (trans (cong (\m => m >>= f) (sym (composeBind g h x)))
        (sym (composeBind f (partialCompose g h) x))))

0 composeCongOuter : {a : Type} -> (f, g, h : PartialMap a) ->
  ((x : a) -> f x = g x) -> (x : a) -> partialCompose f h x = partialCompose g h x
composeCongOuter f g h same x with (h x)
  composeCongOuter f g h same x | Nothing = Refl
  composeCongOuter f g h same x | Just y = same y

-- Lemma 18(1), the composition step, for exact pointwise partial-map equality.
0 commuteCompose : {a : Type} -> (f, g, h : PartialMap a) ->
  ExactCommute f h -> ExactCommute g h -> ExactCommute (partialCompose f g) h
commuteCompose f g h fh gh x =
  trans (composeAssoc f g h x)
    (trans (commuteInner (gh x))
      (trans (sym (composeAssoc f h g x))
        (trans (composeCongOuter (partialCompose f h) (partialCompose h f) g fh x)
          (composeAssoc h f g x))))
  where
  0 commuteInner : partialCompose g h x = partialCompose h g x ->
    partialCompose f (partialCompose g h) x = partialCompose f (partialCompose h g) x
  commuteInner same =
    trans (composeBind f (partialCompose g h) x)
      (trans (cong (\m => m >>= f) same) (sym (composeBind f (partialCompose h g) x)))

0 entryLiftWordCommute : {key : Type} -> {value : key -> Type} -> DecEq key =>
  {a, b : key} -> Not (a = b) -> (f : PartialMap (value a)) ->
  (right : EntryWord key value b) -> ExactCommute (entryLift a f) (runEntryWord right)
entryLiftWordCommute {a} apart f EntryIdentity rows = sym (commuteIdentity (entryLift a f) rows)
entryLiftWordCommute {a} {b} apart f (EntryGenerator g) rows = entryLiftCommute a b apart f g rows
entryLiftWordCommute {a} apart f (EntryCompose outer inner) rows =
  sym (commuteCompose (runEntryWord outer) (runEntryWord inner) (entryLift a f)
    (\xs => sym (entryLiftWordCommute apart f outer xs))
    (\xs => sym (entryLiftWordCommute apart f inner xs)) rows)

0 entryWordsCommute : {key : Type} -> {value : key -> Type} -> DecEq key =>
  {a, b : key} -> Not (a = b) -> (left : EntryWord key value a) ->
  (right : EntryWord key value b) -> ExactCommute (runEntryWord left) (runEntryWord right)
entryWordsCommute apart EntryIdentity right = commuteIdentity (runEntryWord right)
entryWordsCommute apart (EntryGenerator f) right = entryLiftWordCommute apart f right
entryWordsCommute apart (EntryCompose outer inner) right =
  commuteCompose (runEntryWord outer) (runEntryWord inner) (runEntryWord right)
    (entryWordsCommute apart outer right) (entryWordsCommute apart inner right)

0 sameEntriesRelated : {key : Type} -> {value : key -> Type} -> DecEq key =>
  (eqs : (k : key) -> Equivalence (value k)) ->
  (s, t : Maybe (CoeffectContext key value)) ->
  map CoeffectContext.bindings s = map CoeffectContext.bindings t ->
  PartialRelated (CoeffectContext key value) (TableRelated eqs) s t
sameEntriesRelated eqs Nothing Nothing same = PartialUndefined
sameEntriesRelated eqs Nothing (Just _) same = case same of Refl impossible
sameEntriesRelated eqs (Just _) Nothing same = case same of Refl impossible
sameEntriesRelated eqs (Just (MkCoeffectContext rows _)) (Just (MkCoeffectContext other _)) same =
  case same of
    Refl => PartialDefined (\k => maybeRelatedRefl (eqs k) (lookupEntries k rows))

0 keyedTransformationsCommute : {key : Type} -> {value : key -> Type} -> DecEq key =>
  (suite : KeyedOperationSuite key value) -> (left, right : KeyOpCode suite) ->
  Not (operationKey suite left = operationKey suite right) ->
  (leftArg : KeyArgument suite left) -> (rightArg : KeyArgument suite right) ->
  (leftT : PartialEffTransformation (CoeffectContext key value) (keyedPartialEff suite left leftArg)) ->
  (rightT : PartialEffTransformation (CoeffectContext key value) (keyedPartialEff suite right rightArg)) ->
  PartialCommute (tableEquivalence (keyEquivalences suite))
    (runPartialEffTransformation leftT) (runPartialEffTransformation rightT)
keyedTransformationsCommute suite left right apart leftArg rightArg leftT rightT table =
  sameEntriesRelated (keyEquivalences suite)
    (partialCompose (runPartialEffTransformation leftT) (runPartialEffTransformation rightT) table)
    (partialCompose (runPartialEffTransformation rightT) (runPartialEffTransformation leftT) table)
    (trans (project left leftArg leftT right rightArg rightT)
      (trans (entryWordsCommute apart
        (entryTransformation suite left leftArg leftT)
        (entryTransformation suite right rightArg rightT) (bindings table))
        (sym (project right rightArg rightT left leftArg leftT))))
  where
  0 project : (outer : KeyOpCode suite) -> (outerArg : KeyArgument suite outer) ->
    (outerT : PartialEffTransformation (CoeffectContext key value) (keyedPartialEff suite outer outerArg)) ->
    (inner : KeyOpCode suite) -> (innerArg : KeyArgument suite inner) ->
    (innerT : PartialEffTransformation (CoeffectContext key value) (keyedPartialEff suite inner innerArg)) ->
    map CoeffectContext.bindings
      (partialCompose (runPartialEffTransformation outerT) (runPartialEffTransformation innerT) table) =
    partialCompose (runEntryWord (entryTransformation suite outer outerArg outerT))
                   (runEntryWord (entryTransformation suite inner innerArg innerT)) (bindings table)
  project outer outerArg outerT inner innerArg innerT =
    composeProjection CoeffectContext.bindings
      (runPartialEffTransformation outerT) (runPartialEffTransformation innerT)
      (runEntryWord (entryTransformation suite outer outerArg outerT))
      (runEntryWord (entryTransformation suite inner innerArg innerT))
      (transformationEntries suite outer outerArg outerT)
      (transformationEntries suite inner innerArg innerT) table

0 entryWordFrame : {key : Type} -> {value : key -> Type} -> DecEq key =>
  (observed : key) -> {changed : key} -> Not (observed = changed) ->
  (word : EntryWord key value changed) -> (rows, moved : List (Binding key value)) ->
  runEntryWord word rows = Just moved -> lookupEntries observed moved = lookupEntries observed rows
entryWordFrame observed apart EntryIdentity rows moved ran = case ran of Refl => Refl
entryWordFrame observed {changed} apart (EntryGenerator run) rows moved ran
  with (lookupEntries changed rows >>= run)
  entryWordFrame observed apart (EntryGenerator run) rows moved ran | Nothing =
    case ran of Refl impossible
  entryWordFrame observed apart (EntryGenerator run) rows moved ran | Just next =
    case ran of
      Refl => lookupReplaceOtherEntries observed changed apart next rows
entryWordFrame observed apart (EntryCompose outer inner) rows moved ran
  with (runEntryWord inner rows) proof innerRan
  entryWordFrame observed apart (EntryCompose outer inner) rows moved ran | Nothing =
    case ran of Refl impossible
  entryWordFrame observed apart (EntryCompose outer inner) rows moved ran | Just middle =
    trans (entryWordFrame observed apart outer middle moved ran)
          (entryWordFrame observed apart inner rows middle innerRan)

0 keyedTransformationFrame : {key : Type} -> {value : key -> Type} -> DecEq key =>
  (suite : KeyedOperationSuite key value) -> (op : KeyOpCode suite) ->
  (arg : KeyArgument suite op) -> (observed : key) -> Not (observed = operationKey suite op) ->
  (word : PartialEffTransformation (CoeffectContext key value) (keyedPartialEff suite op arg)) ->
  (origin, moved : CoeffectContext key value) ->
  runPartialEffTransformation word origin = Just moved ->
  lookupBinding observed origin = lookupBinding observed moved
keyedTransformationFrame suite op arg observed apart word
  origin@(MkCoeffectContext rows _) moved@(MkCoeffectContext other _) ran =
  sym (entryWordFrame observed apart (entryTransformation suite op arg word) rows other
    (trans (sym (transformationEntries suite op arg word origin))
           (cong (map CoeffectContext.bindings) ran)))

0 samePartial : {state : Type} -> (eq : Equivalence state) -> (result : Maybe state) ->
  PartialRelated state (relation eq) result result
samePartial eq Nothing = PartialUndefined
samePartial eq (Just result) = PartialDefined (reflexive eq result)

0 keyedOutcomeAgreement : {key : Type} -> {value : key -> Type} -> DecEq key =>
  (suite : KeyedOperationSuite key value) -> (op : KeyOpCode suite) ->
  (arg : KeyArgument suite op) -> (origin, moved : CoeffectContext key value) ->
  lookupBinding (operationKey suite op) origin = lookupBinding (operationKey suite op) moved ->
  LiftedOutcomeAgreement (CoeffectContext key value) (tableEquivalence (keyEquivalences suite))
    (map DGamma.Section3DistinctKeys.liftedView (keyedApply suite op arg origin))
    (map DGamma.Section3DistinctKeys.liftedView (keyedApply suite op arg moved))
keyedOutcomeAgreement suite op arg origin moved same =
  agree _ (liftOperationView (operationKey suite op) (localOperation suite op) arg origin)
    (trans (liftOperationView (operationKey suite op) (localOperation suite op) arg moved)
      (cong (map (placeResult (operationKey suite op) moved))
        (sym (cong (\item => item >>= runOperation (localOperation suite op) arg) same))))
  where
  0 agree : (chosen : Maybe (value (operationKey suite op),
              PartialMap (value (operationKey suite op)), KeyOutcome suite op)) ->
    map DGamma.Section3DistinctKeys.liftedView (keyedApply suite op arg origin) =
      map (placeResult (operationKey suite op) origin) chosen ->
    map DGamma.Section3DistinctKeys.liftedView (keyedApply suite op arg moved) =
      map (placeResult (operationKey suite op) moved) chosen ->
    LiftedOutcomeAgreement (CoeffectContext key value) (tableEquivalence (keyEquivalences suite))
      (map DGamma.Section3DistinctKeys.liftedView (keyedApply suite op arg origin))
      (map DGamma.Section3DistinctKeys.liftedView (keyedApply suite op arg moved))
  agree Nothing fromOrigin fromMoved = rewrite fromOrigin in rewrite fromMoved in LiftedOutcomesUndefined
  agree (Just (_, undo, _)) fromOrigin fromMoved =
    rewrite fromOrigin in rewrite fromMoved in
      LiftedOutcomesAgree Refl (\probe => samePartial (tableEquivalence (keyEquivalences suite))
        (liftedInverse (operationKey suite op) undo probe))

0 forgetAgreement : {state, out : Type} -> {eq : Equivalence state} ->
  {s, t : Maybe (state, PartialMap state, out)} ->
  LiftedOutcomeAgreement state eq s t ->
  PartialEffectYieldAgreement state eq
    (map DGamma.Section3DistinctKeys.forgetOutcome s)
    (map DGamma.Section3DistinctKeys.forgetOutcome t)
forgetAgreement LiftedOutcomesUndefined = PartialEffectBothUndefined
forgetAgreement (LiftedOutcomesAgree _ sameUndo) = PartialEffectYieldsAgree sameUndo

0 outcomeAgreementToEffect : {key : Type} -> {value : key -> Type} -> DecEq key =>
  (suite : KeyedOperationSuite key value) -> (op : KeyOpCode suite) ->
  (arg : KeyArgument suite op) -> (origin, moved : CoeffectContext key value) ->
  LiftedOutcomeAgreement (CoeffectContext key value) (tableEquivalence (keyEquivalences suite))
    (map DGamma.Section3DistinctKeys.liftedView (keyedApply suite op arg origin))
    (map DGamma.Section3DistinctKeys.liftedView (keyedApply suite op arg moved)) ->
  PartialEffectYieldAgreement (CoeffectContext key value) (tableEquivalence (keyEquivalences suite))
    (keyedPartialEff suite op arg origin) (keyedPartialEff suite op arg moved)
outcomeAgreementToEffect suite op arg origin moved agreement =
  rewrite dropLiftedOutcome (keyedApply suite op arg origin) in
  rewrite dropLiftedOutcome (keyedApply suite op arg moved) in
  forgetAgreement agreement

0 keyedYieldsAndOutcomes : {key : Type} -> {value : key -> Type} -> DecEq key =>
  (suite : KeyedOperationSuite key value) -> (own, other : KeyOpCode suite) ->
  Not (operationKey suite own = operationKey suite other) ->
  (ownArg : KeyArgument suite own) -> (otherArg : KeyArgument suite other) ->
  (move : PartialEffTransformation (CoeffectContext key value) (keyedPartialEff suite other otherArg)) ->
  (origin : CoeffectContext key value) ->
  (PartialEffectYieldStableUnder (tableEquivalence (keyEquivalences suite))
     (keyedPartialEff suite own ownArg) (runPartialEffTransformation move) origin,
   LiftedOutcomeStableUnder suite own ownArg (runPartialEffTransformation move) origin)
keyedYieldsAndOutcomes suite own other apart ownArg otherArg move origin
  with (runPartialEffTransformation move origin) proof ran
  keyedYieldsAndOutcomes suite own other apart ownArg otherArg move origin | Nothing = ((), ())
  keyedYieldsAndOutcomes suite own other apart ownArg otherArg move origin | Just moved =
    let agreement = keyedOutcomeAgreement suite own ownArg origin moved
          (keyedTransformationFrame suite other otherArg (operationKey suite own) apart move origin moved ran)
    in (outcomeAgreementToEffect suite own ownArg origin moved agreement, agreement)

||| Theorem 40 (paper lines 1025–1033): operations at distinct keys are
||| independent. Successful forward, inverse and composed moves preserve the
||| other key's exact lookup, so both a yielded inverse and its outcome are
||| determined by the same local input before and after the foreign move.
export
theorem40DistinctKeysIndependent : {key : Type} -> {value : key -> Type} ->
  distinctKeysIndependent key value
theorem40DistinctKeysIndependent keyEq suite left right apart =
  MkLiftedOperationsIndependent
    (\leftArg, rightArg => MkPartialEffectIndependent
      (keyedTransformationsCommute @{keyEq} suite left right apart leftArg rightArg)
      (\move, origin => fst (keyedYieldsAndOutcomes @{keyEq}
        suite left right apart leftArg rightArg move origin))
      (\move, origin => fst (keyedYieldsAndOutcomes @{keyEq}
        suite right left (\eq => apart (sym eq)) rightArg leftArg move origin)))
    (\leftArg, rightArg, move, origin => snd (keyedYieldsAndOutcomes @{keyEq}
      suite left right apart leftArg rightArg move origin))
    (\leftArg, rightArg, move, origin => snd (keyedYieldsAndOutcomes @{keyEq}
      suite right left (\eq => apart (sym eq)) rightArg leftArg move origin))
