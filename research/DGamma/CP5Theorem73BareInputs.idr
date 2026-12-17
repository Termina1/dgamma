module DGamma.CP5Theorem73BareInputs

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R13ControlRoster
import DGamma.Effects
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 pendingTag : {name : Type} -> DecEq name -> name -> List (name, Nat) -> Maybe Nat
pendingTag ne actor [] = Nothing
pendingTag ne actor ((candidate, tag) :: rest) = case decEq @{ne} actor candidate of
  Yes _ => Just tag
  No _ => pendingTag ne actor rest

public export
0 clearTag : {name : Type} -> DecEq name -> name -> List (name, Nat) -> List (name, Nat)
clearTag ne actor [] = []
clearTag ne actor ((candidate, tag) :: rest) = case decEq @{ne} actor candidate of
  Yes _ => rest
  No _ => (candidate, tag) :: clearTag ne actor rest

public export
0 cursorTag : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> name -> SystemState name key value world error -> Maybe Nat
cursorTag ne actor cut = case lookupFiber @{ne} actor (registry cut) of
  Just fiber => case fiberLifecycle fiber of
    Reloading (step :: _) _ _ => registrationYieldTag step
    _ => Nothing
  Nothing => Nothing

public export
0 advancedTag : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> name -> SystemState name key value world error -> RuleTag -> Maybe Nat
advancedTag ne actor cut LIterTag = cursorTag ne actor cut
advancedTag ne actor cut LFinishTag = cursorTag ne actor cut
advancedTag ne actor cut LDivertTag = cursorTag ne actor cut
advancedTag ne actor cut _ = Nothing

public export
0 spend : {name : Type} -> DecEq name -> name -> Maybe Nat -> List (name, Nat) -> Maybe (List (name, Nat))
spend ne actor due pending = case (pendingTag ne actor pending, due) of
  (Nothing, Nothing) => Just pending
  (Just held, Just tag) => case decEq held tag of
    Yes _ => Just (clearTag ne actor pending)
    No _ => Nothing
  _ => Nothing

public export
0 registrationLedgerStep : {name, key, world, error : Type} -> {value : key -> Type} ->
  RegistrationProtocol key value world error -> DecEq name ->
  SystemState name key value world error -> Action name key value world error -> RuleTag ->
  List (name, Nat) -> Maybe (List (name, Nat))
registrationLedgerStep protocol ne cut (OInsert _ (ChildOf parent) _) _ pending =
  case (pendingTag ne parent pending, cursorTag ne parent cut) of
    (Nothing, Just tag) => case registrationCatalog protocol tag of
      Just _ => Just ((parent, tag) :: pending)
      Nothing => Nothing
    _ => Nothing
registrationLedgerStep _ ne cut (LAdvance actor) rule pending =
  spend ne actor (advancedTag ne actor cut rule) pending
registrationLedgerStep _ ne _ (LBegin actor) _ pending = spend ne actor Nothing pending
registrationLedgerStep _ ne _ (LDivert actor) _ pending = spend ne actor Nothing pending
registrationLedgerStep _ ne _ (LLeave actor) _ pending = spend ne actor Nothing pending
registrationLedgerStep _ ne _ (LUnload actor) _ pending = spend ne actor Nothing pending
registrationLedgerStep _ _ _ _ _ pending = Just pending

public export
0 registrationLedger : {name, key, world, error : Type} -> {value : key -> Type} ->
  RegistrationProtocol key value world error -> DecEq name ->
  {first, end : SystemState name key value world error} ->
  Transitions first end -> List (name, Nat) -> Maybe (List (name, Nat))
registrationLedger _ _ NoTransitions pending = Just pending
registrationLedger protocol ne (MoreTransitions {first} edge tail) pending =
  case registrationLedgerStep protocol ne first (transitionAction edge) (transitionTag edge) pending of
    Nothing => Nothing
    Just next => registrationLedger protocol ne tail next

||| H1 (Def. 47, lines 1315–1319). A child insert opens one ticket for
||| the tag at its parent's actual cursor; `RegistrationDiscipline` separately
||| authenticates the inserted component and inverse-retirement provenance.
||| A successful tagged iteration (including a post-step diversion) must spend
||| that ticket. An actor cannot take another lifecycle step while its ticket
||| is pending, and no ticket can be duplicated or left unspent at the end.
public export
0 RegistrationsTaken : {name, key, world, error : Type} -> {value : key -> Type} ->
  RegistrationProtocol key value world error -> DecEq name ->
  {first, end : SystemState name key value world error} -> Transitions first end -> Type
RegistrationsTaken protocol ne trace = registrationLedger protocol ne trace [] = Just []

||| Chronological generated controls, erasing birth ordinals but keeping the
||| raw actor and multiplicity. The checked-cut scan excludes root commands.
public export
0 generatedControlNameWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  (name -> name) -> DecEq name -> {first, end : SystemState name key value world error} ->
  Transitions first end -> List (Bool, name)
generatedControlNameWord rename ne trace =
  map (\(_, removal, current) => (removal, rename (generationName current)))
    (l3r13ControlRoster ne 0 [] trace)

||| H2: compare the generated commands by kind and renamed raw actor, without
||| assuming their birth positions already match. Adjacent swaps allow the
||| order-free theorem's chronology; literal word equality is a special case.
public export
0 SameGeneratedOrchestrationUnder : {name, key, world, error : Type} -> {value : key -> Type} ->
  NameBijection name -> DecEq name -> {first, endL, endR : SystemState name key value world error} ->
  Transitions first endL -> Transitions first endR -> Type
SameGeneratedOrchestrationUnder chi ne left right =
  Permutation (generatedControlNameWord (renameForward chi) ne left)
    (generatedControlNameWord id ne right)

||| Paper orchestration letters (Def. 47, lines 1315–1325; Thm. 73,
||| lines 2302–2307). A child O-Insert in the split host is part of the
||| parent's registering iteration, not an orchestration input. Retire and
||| Remove keep their position in the word even on generated names.
public export
0 orchestrationLetter : {name, key, world, error : Type} -> {value : key -> Type} ->
  (name -> name) -> Action name key value world error -> Maybe (Action name key value world error)
orchestrationLetter rename (OInsert n Root component) = Just (OInsert (rename n) Root component)
orchestrationLetter rename (ORetire n) = Just (ORetire (rename n))
orchestrationLetter rename (ORemove n) = Just (ORemove (rename n))
orchestrationLetter _ _ = Nothing

public export
0 keepOrchestrationLetter : {0 a : Type} -> Maybe a -> List a -> List a
keepOrchestrationLetter Nothing rest = rest
keepOrchestrationLetter (Just letter) rest = letter :: rest

public export
0 orchestrationActions : {name, key, world, error : Type} -> {value : key -> Type} ->
  (name -> name) -> List (Action name key value world error) -> List (Action name key value world error)
orchestrationActions _ [] = []
orchestrationActions rename (action :: rest) =
  keepOrchestrationLetter (orchestrationLetter rename action) (orchestrationActions rename rest)

public export
0 orchestrationWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  (name -> name) -> {0 first, end : SystemState name key value world error} ->
  Transitions first end -> List (Action name key value world error)
orchestrationWord _ NoTransitions = []
orchestrationWord rename (MoreTransitions step rest) =
  keepOrchestrationLetter (orchestrationLetter rename (transitionAction step)) (orchestrationWord rename rest)

||| Bare full-word hypothesis: a single raw-name bijection (Lemma 56,
||| lines 1763–1778), with no alignment of generated births assumed. It
||| asks for the same chronological word, not just two separate projections
||| or a permutation. Raw uniqueness in the proposed bridge excludes reuse.
public export
0 SameOrchestrationWordUnder : {name, key, world, error : Type} -> {value : key -> Type} ->
  NameBijection name -> {0 first, endL, endR : SystemState name key value world error} ->
  Transitions first endL -> Transitions first endR -> Type
SameOrchestrationWordUnder chi left right =
  orchestrationWord (renameForward chi) left = orchestrationWord id right
