module DGamma.CP5CanonicalStableRenaming

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalClassAlphabet
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.Metatheory
import DGamma.CP5CanonicalStableBirth
import DGamma.CP5CanonicalStableScope
import DGamma.CP5CanonicalStableSlots
import DGamma.CP5FiniteNameExtensionSpike
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.CP5UniqueRawNameInsertions
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

private
0 memberMap : {a, b : Type} -> (f : a -> b) -> {x : a} -> {xs : List a} -> Elem x xs -> Elem (f x) (map f xs)
memberMap f Here = Here
memberMap f (There later) = There (memberMap f later)

private
0 memberSource : {a, b : Type} -> (f : a -> b) -> (xs : List a) -> {y : b} -> Elem y (map f xs) -> (x : a ** (Elem x xs, f x = y))
memberSource f [] none = void (uninhabited none)
memberSource f (x :: _) Here = (x ** (Here, Refl))
memberSource f (_ :: rest) (There later) = case memberSource f rest later of
  (x ** (member, exact)) => (x ** (There member, exact))

private
0 distinctSet : {a : Type} -> (eq : DecEq a) -> (xs : List a) ->
  (set : List a ** (UniqueKeys set, (x : a) -> (Elem x xs -> Elem x set, Elem x set -> Elem x xs)))
distinctSet eq [] = ([] ** (UniqueNil, \_ => (id, id)))
distinctSet eq (head :: tail) = case distinctSet eq tail of
  (remainder ** (unique, holds)) => case isElem @{eq} head remainder of
    Yes present => (remainder ** (unique, \x => (reuse holds present x, There . snd (holds x))))
    No absent => (head :: remainder ** (UniqueCons absent unique, \x => (keep (fst (holds x)), keep (snd (holds x)))))
  where
    0 keep : {head, x : a} -> {xs, ys : List a} -> (Elem x xs -> Elem x ys) -> Elem x (head :: xs) -> Elem x (head :: ys)
    keep go Here = Here
    keep go (There later) = There (go later)

    0 reuse : {rest : List a} -> ((x : a) -> (Elem x tail -> Elem x rest, Elem x rest -> Elem x tail)) ->
      Elem head rest -> (x : a) -> Elem x (head :: tail) -> Elem x rest
    reuse holds present _ Here = present
    reuse holds present x (There later) = fst (holds x) later

private
0 uniqueMapped : {a, b : Type} -> (f : a -> b) -> (xs : List a) -> UniqueKeys xs ->
  ((x, y : a) -> Elem x xs -> Elem y xs -> f x = f y -> x = y) -> UniqueKeys (map f xs)
uniqueMapped f [] UniqueNil injective = UniqueNil
uniqueMapped f (head :: tail) (UniqueCons absent unique) injective = UniqueCons headAbsent
  (uniqueMapped f tail unique (\x, y, px, py => injective x y (There px) (There py)))
  where
    0 headAbsent : Not (Elem (f head) (map f tail))
    headAbsent appears = case memberSource f tail appears of
      (x ** (from, exact)) => absent (replace {p = \a => Elem a tail} (injective x head (There from) Here exact) from)

private
0 appendMembership : {a : Type} -> {x : a} -> (xs, ys : List a) ->
  (Elem x (xs ++ ys) -> Either (Elem x xs) (Elem x ys), Either (Elem x xs) (Elem x ys) -> Elem x (xs ++ ys))
appendMembership [] ys = (Right, eliminate)
  where
    0 eliminate : Either (Elem x []) (Elem x ys) -> Elem x ys
    eliminate (Right found) = found
    eliminate (Left none) = void (uninhabited none)
appendMembership (head :: tail) ys = (split, join)
  where
    0 split : {wanted : a} -> Elem wanted (head :: tail ++ ys) -> Either (Elem wanted (head :: tail)) (Elem wanted ys)
    split Here = Left Here
    split (There later) = case fst (appendMembership tail ys) later of
      Left local => Left (There local)
      Right over => Right over

    0 join : {wanted : a} -> Either (Elem wanted (head :: tail)) (Elem wanted ys) -> Elem wanted (head :: tail ++ ys)
    join (Left Here) = Here
    join (Left (There later)) = There (snd (appendMembership tail ys) (Left later))
    join (Right later) = There (snd (appendMembership tail ys) (Right later))

private
0 stampMapInjective : {name : Type} -> (mapping : RegistrationGenerationBijection name) ->
  (a, b : RegistrationGeneration name) -> generationForward mapping a = generationForward mapping b -> a = b
stampMapInjective mapping a b same = trans (sym (generationLeftInverse mapping a))
  (trans (cong (generationBackward mapping) same) (generationLeftInverse mapping b))

||| The complete retained alphabet (including physically removed generated
||| names) receives a single raw-name bijection extending the accepted
||| generation matching. Its action-label use is not restricted to the
||| endpoint-current destinations of `CurrentEndpointRenaming`.
public export
record StableTapeRenaming {name, key, world, error : Type} {value : key -> Type}
  {ne : DecEq name} {ke : DecEq key} {initial, finalL, finalR : SystemState name key value world error}
  {left : Transitions initial finalL} {right : Transitions initial finalR}
  (inputs : SameOrchestrationModuloGenerated ne ke left right)
  (births : O20PairedNativeChronologies name key world error value ne (generatedGenerationBijection inputs) left right
    (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))) where
  constructor MkStableTapeRenaming
  tapeNameBijection : NameBijection name
  0 tapeBirthMapped : (stamp : RegistrationGeneration name) -> RetainedBirthDomain left (leftChronology births) stamp ->
    renameForward tapeNameBijection (generationName stamp) = generationName (generationForward (generatedGenerationBijection inputs) stamp)

export
0 nativeStableTapeRenaming : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  (births : O20PairedNativeChronologies name key world error value ne (generatedGenerationBijection inputs) left right
    (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))) ->
  UniqueRawNameInsertions name key world error value ne ke left ->
  UniqueRawNameInsertions name key world error value ne ke right -> StableTapeRenaming inputs births
nativeStableTapeRenaming {name} {key} {world} {error} {value} ne ke left right inputs births uniqueL uniqueR =
  case distinctSet (generationDictionary @{ne}) (rootBirthAnchors 0 left ++ birthStamps (leftChronology births)) of
    (stamps ** (unique, complete)) => make stamps unique complete
  where
    0 target : RegistrationGeneration name -> RegistrationGeneration name
    target = generationForward (generatedGenerationBijection inputs)

    0 inRight : (stamp : RegistrationGeneration name) -> RetainedBirthDomain left (leftChronology births) stamp ->
      RetainedBirthDomain right (rightChronology births) (target stamp)
    inRight stamp (Left root) = Left (replace {p = Elem (target stamp)} (matchedRootBirthAnchors (externalRootGenerationsCoupled inputs)) (memberMap target root))
    inRight stamp (Right kept) = Right (fst (retainedStampTransport (chronologyPairing births) stamp) kept)

    0 pairOwners : RegistrationGeneration name -> (name, name)
    pairOwners stamp = (generationName stamp, generationName (target stamp))

    0 mapComposed : {a, b, c : Type} -> (f : b -> c) -> (g : a -> b) -> (xs : List a) -> map (f . g) xs = map f (map g xs)
    mapComposed f g [] = Refl
    mapComposed f g (x :: xs) = cong (f (g x) ::) (mapComposed f g xs)

    0 make : (stamps : List (RegistrationGeneration name)) -> UniqueKeys stamps ->
      ((stamp : RegistrationGeneration name) ->
        (Elem stamp (rootBirthAnchors 0 left ++ birthStamps (leftChronology births)) -> Elem stamp stamps,
         Elem stamp stamps -> Elem stamp (rootBirthAnchors 0 left ++ birthStamps (leftChronology births)))) ->
      StableTapeRenaming inputs births
    make stamps unique complete = seal (extendFiniteNames ne (map pairOwners stamps)
      (replace {p = UniqueKeys} (mapComposed fst pairOwners stamps) (uniqueMapped (fst . pairOwners) stamps unique injectLeft))
      (replace {p = UniqueKeys} (mapComposed snd pairOwners stamps) (uniqueMapped (snd . pairOwners) stamps unique injectRight)))
      where
        0 domain : (stamp : RegistrationGeneration name) -> Elem stamp stamps -> RetainedBirthDomain left (leftChronology births) stamp
        domain stamp member = fst (appendMembership (rootBirthAnchors 0 left) (birthStamps (leftChronology births))) (snd (complete stamp) member)

        0 injectLeft : (a, b : RegistrationGeneration name) -> Elem a stamps -> Elem b stamps -> generationName a = generationName b -> a = b
        injectLeft a b pa pb = nativeDomainRawInjective left (leftChronologyScan births) uniqueL a b (domain a pa) (domain b pb)

        0 injectRight : (a, b : RegistrationGeneration name) -> Elem a stamps -> Elem b stamps -> generationName (target a) = generationName (target b) -> a = b
        injectRight a b pa pb same = stampMapInjective (generatedGenerationBijection inputs) a b
          (nativeDomainRawInjective right (rightChronologyScan births) uniqueR (target a) (target b)
            (inRight a (domain a pa)) (inRight b (domain b pb)) same)

        0 seal : FiniteNameExtension name (map pairOwners stamps) -> StableTapeRenaming inputs births
        seal extended = MkStableTapeRenaming (chosenNames extended) (\stamp, actual => extendsPairs extended (generationName stamp) (generationName (target stamp))
          (memberMap pairOwners (fst (complete stamp) (snd (appendMembership (rootBirthAnchors 0 left) (birthStamps (leftChronology births))) actual))))

export
0 stableTapeKeepsLiteralRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  {births : O20PairedNativeChronologies name key world error value ne (generatedGenerationBijection inputs) left right
    (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))} ->
  (map : StableTapeRenaming inputs births) -> (stamp : RegistrationGeneration name) -> Elem stamp (rootBirthAnchors 0 left) ->
  renameForward (tapeNameBijection map) (generationName stamp) = generationName stamp
stableTapeKeepsLiteralRoot {inputs} map stamp present = trans (tapeBirthMapped map stamp (Left present))
  (rootBirthAnchorFixesName (externalRootGenerationsCoupled inputs) stamp present)

public export
renamedGuardAction : {name, key, world, error : Type} -> {value : key -> Type} ->
  NameBijection name -> Action name key value world error -> Action name key value world error
renamedGuardAction move (OInsert owner Root component) = OInsert (renameForward move owner) Root component
renamedGuardAction move (OInsert owner (ChildOf parent) component) = OInsert (renameForward move owner) (ChildOf (renameForward move parent)) component
renamedGuardAction move (ORetire owner) = ORetire (renameForward move owner)
renamedGuardAction move (ORemove owner) = ORemove (renameForward move owner)
renamedGuardAction move (LBegin owner) = LBegin (renameForward move owner)
renamedGuardAction move (LAdvance owner) = LAdvance (renameForward move owner)
renamedGuardAction move (LDivert owner) = LDivert (renameForward move owner)
renamedGuardAction move (LLeave owner) = LLeave (renameForward move owner)
renamedGuardAction move (LUnload owner) = LUnload (renameForward move owner)

||| Birth arguments read back under the same Lemma-56 extension, at both
||| their ordinary child argument and their actual retained parent scope.
export
0 stableRenamedRetainedInsert : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  (births : O20PairedNativeChronologies name key world error value ne (generatedGenerationBijection inputs) left right
    (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))) ->
  (premisesL : CanonicalizationPremises name key world error value protocol ne ke left) ->
  (premisesR : CanonicalizationPremises name key world error value protocol ne ke right) ->
  UniqueRawNameInsertions name key world error value ne ke left ->
  UniqueRawNameInsertions name key world error value ne ke right ->
  ClosingFreeReduction name key world error value protocol ne ke left -> ClosingFreeReduction name key world error value protocol ne ke right ->
  (map : StableTapeRenaming inputs births) -> (source, target : RegistrationEvent name key world error value) ->
  Elem source (leftChronology births) -> Elem target (rightChronology births) ->
  RegistrationEventMatch (generatedGenerationBijection inputs) source target ->
  renamedGuardAction (tapeNameBijection map) (OInsert (eventChild source) (ChildOf (eventParent source)) (eventComponent source)) =
    OInsert (eventChild target) (ChildOf (eventParent target)) (eventComponent target)
stableRenamedRetainedInsert {name} {key} {world} {error} {value} ne ke protocol left right inputs births premisesL premisesR
    uniqueL uniqueR reductionL reductionR map source target ps pt paired =
  case retainedParentInAddressDomain ne ke protocol left (leftChronologyScan births) premisesL uniqueL reductionL source ps of
    (stampL ** (linkL, domainL, _)) => case retainedParentInAddressDomain ne ke protocol right (rightChronologyScan births) premisesR uniqueR reductionR target pt of
      (stampR ** (linkR, _, _)) => finish stampL stampR domainL linkL linkR (trans
          (cong (generationForward (generatedGenerationBijection inputs)) (sym (asParent source (leftMatchedActivation paired)
            (leftActivationPresent paired) stampL linkL))) (trans (matchedParentGeneration paired)
          (asParent target (rightMatchedActivation paired) (rightActivationPresent paired) stampR linkR)))
  where
    0 asParent : (event : RegistrationEvent name key world error value) -> (act : RegistrationActivation name) ->
      eventParentActivation event = Just act -> (stamp : RegistrationGeneration name) ->
      registrationLink event = Just (stamp, eventChildPosition event) -> activationParentGeneration act = stamp
    asParent event act observed stamp link = cong fst (justInjective (trans
      (sym (cong (mapFunctor (\a => (activationParentGeneration a, eventChildPosition event))) observed)) link))
      where
        0 mapFunctor : {a, b : Type} -> (a -> b) -> Maybe a -> Maybe b
        mapFunctor = Prelude.map

    0 child : renameForward (tapeNameBijection map) (eventChild source) = eventChild target
    child = trans (cong (renameForward (tapeNameBijection map)) (sym (eventStampOwnsChild (leftChronologyScan births) source ps)))
      (trans (tapeBirthMapped map (eventChildGeneration source) (Right (stampOccurs ps)))
        (trans (cong generationName (matchedChildGeneration paired)) (eventStampOwnsChild (rightChronologyScan births) target pt)))

    0 finish : (stampL, stampR : RegistrationGeneration name) -> RetainedBirthDomain left (leftChronology births) stampL ->
      registrationLink source = Just (stampL, eventChildPosition source) -> registrationLink target = Just (stampR, eventChildPosition target) ->
      generationForward (generatedGenerationBijection inputs) stampL = stampR ->
      renamedGuardAction (tapeNameBijection map) (OInsert (eventChild source) (ChildOf (eventParent source)) (eventComponent source)) =
        OInsert (eventChild target) (ChildOf (eventParent target)) (eventComponent target)
    finish stampL stampR domain beforeL beforeR same = case (nativeParentBeforeRetained ne ke left (replayAligned (chainReplayCapital premisesL))
        (leftChronologyScan births) source ps, nativeParentBeforeRetained ne ke right (replayAligned (chainReplayCapital premisesR))
        (rightChronologyScan births) target pt) of
      ((rawL ** (linkL, bornL, _)), (rawR ** (linkR, bornR, _))) => rewrite child in rewrite matchedComponent paired in
        cong (\parent => OInsert (eventChild target) (ChildOf parent) (eventComponent target))
          (trans (cong (renameForward (tapeNameBijection map) . generationName) (trans (sym (currentBirthStampExact bornL))
              (cong fst (justInjective (trans (sym linkL) beforeL)))))
            (trans (tapeBirthMapped map stampL domain) (cong generationName (trans same
              (trans (cong fst (justInjective (trans (sym beforeR) linkR))) (currentBirthStampExact bornR))))))
