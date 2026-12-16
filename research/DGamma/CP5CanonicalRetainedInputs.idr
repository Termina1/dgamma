module DGamma.CP5CanonicalRetainedInputs

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5CanonicalInputRoster
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R22LocateRetainedCut
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R13PacketRow

import DGamma.CP5CanonicalRootProjection

import DGamma.CP5O20ChronologyPairingSpike
import Data.List
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

public export
birthStamps : {name, key, world, error : Type} -> {value : key -> Type} ->
  List (RegistrationEvent name key world error value) -> List (RegistrationGeneration name)
birthStamps = map eventChildGeneration

private
0 stampOccurs : {name, key, world, error : Type} -> {value : key -> Type} ->
  {events : List (RegistrationEvent name key world error value)} -> {event : RegistrationEvent name key world error value} ->
  Elem event events -> Elem (eventChildGeneration event) (birthStamps events)
stampOccurs Here = Here
stampOccurs (There rest) = There (stampOccurs rest)

private
0 stampAtEvent : {name, key, world, error : Type} -> {value : key -> Type} ->
  (events : List (RegistrationEvent name key world error value)) -> {stamp : RegistrationGeneration name} ->
  Elem stamp (birthStamps events) ->
  (event : RegistrationEvent name key world error value ** (Elem event events, eventChildGeneration event = stamp))
stampAtEvent [] none = void (uninhabited none)
stampAtEvent (event :: _) Here = (event ** (Here, Refl))
stampAtEvent (_ :: tail) (There later) = case stampAtEvent tail later of
  (event ** (inside, same)) => (event ** (There inside, same))

||| Derive a common set of retained generation IDs, including generated births
||| that were physically removed by the endpoint. Neither endpoint support
||| nor raw-name lookup stands in for either actual historical scan.
export
0 retainedStampTransport : {name, key, world, error : Type} -> {value : key -> Type} ->
  {mapping : RegistrationGenerationBijection name} -> {ls, rs : List (RegistrationEvent name key world error value)} ->
  (paired : O20ChronologyPairing mapping ls rs) -> (stamp : RegistrationGeneration name) ->
  (Elem stamp (birthStamps ls) -> Elem (generationForward mapping stamp) (birthStamps rs),
   Elem (generationForward mapping stamp) (birthStamps rs) -> Elem stamp (birthStamps ls))
retainedStampTransport {mapping} {ls} {rs} paired stamp = (forward, backward)
  where
    0 forward : Elem stamp (birthStamps ls) -> Elem (generationForward mapping stamp) (birthStamps rs)
    forward member = case stampAtEvent ls member of
      (event ** (from, exact)) => case o20ChronologyLeftCovered paired event from of
        (peer ** (to, matched)) => replace {p = \seen => Elem seen (birthStamps rs)}
          (trans (sym (matchedChildGeneration matched)) (cong (generationForward mapping) exact)) (stampOccurs to)

    0 equalPreimages : {a, b : RegistrationGeneration name} -> generationForward mapping a = generationForward mapping b -> a = b
    equalPreimages {a} {b} same = trans (sym (generationLeftInverse mapping a))
      (trans (cong (generationBackward mapping) same) (generationLeftInverse mapping b))

    0 backward : Elem (generationForward mapping stamp) (birthStamps rs) -> Elem stamp (birthStamps ls)
    backward member = case stampAtEvent rs member of
      (event ** (from, exact)) => case o20ChronologyRightCovered paired event from of
        (peer ** (to, matched)) => replace {p = \seen => Elem seen (birthStamps ls)}
          (equalPreimages (trans (matchedChildGeneration matched) exact)) (stampOccurs to)

private
inStamps : {name : Type} -> DecEq name => RegistrationGeneration name -> List (RegistrationGeneration name) -> Bool
inStamps stamp roster = isYes (isElem stamp roster)

private
0 sameMembership : {entry : Type} -> {x, y : entry} -> {xs, ys : List entry} ->
  (left : Dec (Elem x xs)) -> (right : Dec (Elem y ys)) ->
  (Elem x xs -> Elem y ys, Elem y ys -> Elem x xs) -> isYes left = isYes right
sameMembership (Yes _) (Yes _) _ = Refl
sameMembership (No _) (No _) _ = Refl
sameMembership (Yes present) (No absent) (forth, _) = void (absent (forth present))
sameMembership (No absent) (Yes present) (_, back) = void (absent (back present))

private
stampDecision : {name : Type} -> DecEq name =>
  (stamp : RegistrationGeneration name) -> (roster : List (RegistrationGeneration name)) -> Dec (Elem stamp roster)
stampDecision = isElem

private
0 retainedAtMappedStamp : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {mapping : RegistrationGenerationBijection name} ->
  {ls, rs : List (RegistrationEvent name key world error value)} -> O20ChronologyPairing mapping ls rs ->
  (stamp : RegistrationGeneration name) ->
  inStamps @{ne} stamp (birthStamps ls) = inStamps @{ne} (generationForward mapping stamp) (birthStamps rs)
retainedAtMappedStamp ne {mapping} {ls} {rs} paired stamp = sameMembership
  (stampDecision @{ne} stamp (birthStamps ls)) (stampDecision @{ne} (generationForward mapping stamp) (birthStamps rs))
  (retainedStampTransport paired stamp)

private
selectOne : {a : Type} -> Bool -> a -> List a
selectOne False _ = []
selectOne True value = [value]

private
retainedHead : {name : Type} -> (ne : DecEq name) -> List (RegistrationGeneration name) ->
  (RegistrationGeneration name -> RegistrationGeneration name) -> (Nat, Bool, RegistrationGeneration name) ->
  List (Bool, RegistrationGeneration name)
retainedHead ne roster move (_, kind, stamp) = selectOne (inStamps @{ne} stamp roster) (kind, move stamp)

public export
0 retainedControlWord : {name : Type} -> (ne : DecEq name) -> List (RegistrationGeneration name) ->
  (RegistrationGeneration name -> RegistrationGeneration name) -> List (Nat, Bool, RegistrationGeneration name) ->
  List (Bool, RegistrationGeneration name)
retainedControlWord ne roster move [] = []
retainedControlWord ne roster move (head :: tail) = retainedHead ne roster move head ++ retainedControlWord ne roster move tail

private
0 retainedHeadsAgree : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {mapping : RegistrationGenerationBijection name} ->
  {0 a9 : GeneratedOrchestrationMatched name key world error value ne left right mapping} ->
  {ls, rs : List (RegistrationEvent name key world error value)} -> O20ChronologyPairing mapping ls rs ->
  {x, y : (Nat, Bool, RegistrationGeneration name)} -> PairedControl a9 x y ->
  retainedHead ne (birthStamps ls) (generationForward mapping) x = retainedHead ne (birthStamps rs) id y
retainedHeadsAgree ne {a9} {rs} paired (PairFromA9 event) = cong2 selectOne
  (trans (retainedAtMappedStamp ne paired (generatedCurrent event))
    (cong (\stamp => inStamps @{ne} stamp (birthStamps rs)) (generatedForwardGeneration a9 event)))
  (cong2 (,) (sym (generatedForwardKind a9 event)) (generatedForwardGeneration a9 event))

private
0 retainedWordsAgree : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {mapping : RegistrationGenerationBijection name} ->
  {0 a9 : GeneratedOrchestrationMatched name key world error value ne left right mapping} ->
  {ls, rs : List (RegistrationEvent name key world error value)} -> O20ChronologyPairing mapping ls rs ->
  {xs, ys : List (Nat, Bool, RegistrationGeneration name)} -> MatchedPositions (PairedControl a9) xs ys ->
  retainedControlWord ne (birthStamps ls) (generationForward mapping) xs = retainedControlWord ne (birthStamps rs) id ys
retainedWordsAgree ne paired EndPositions = Refl
retainedWordsAgree ne paired (NextPosition head tail) =
  cong2 (++) (retainedHeadsAgree ne paired head) (retainedWordsAgree ne paired tail)

||| The independent input chains and the common retained birth roster read
||| from the original traces. Closing registrations do not consume birth IDs
||| and their controls do not consume slots of the retained control chain.
public export
record GuardInputRoster {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key)
  {initial, endL, endR : SystemState name key value world error}
  (left : Transitions initial endL) (right : Transitions initial endR)
  (inputs : SameOrchestrationModuloGenerated ne ke left right) where
  constructor MkGuardInputRoster
  0 retainedBirthChronologies : O20PairedNativeChronologies name key world error value ne (generatedGenerationBijection inputs) left right
    (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))
  0 sameRootChain : rootProjection ne left = rootProjection ne right
  0 sameRetainedControlChain : retainedControlWord ne (birthStamps (leftChronology retainedBirthChronologies))
    (generationForward (generatedGenerationBijection inputs)) (l3r13ControlRoster ne 0 [] left) =
    retainedControlWord ne (birthStamps (rightChronology retainedBirthChronologies)) id (l3r13ControlRoster ne 0 [] right)

||| There is no assumption identifying original discarded births. As their
||| stamps are not in the bilateral retained roster, strict A9 suffices to
||| erase the corresponding controls from both chronological scans.
export
0 guardInputRoster : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {initial, endL, endR : SystemState name key value world error} ->
  (left : Transitions initial endL) -> (right : Transitions initial endR) ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  GeneratedOrchestrationMatched name key world error value ne left right (generatedGenerationBijection inputs) ->
  GuardInputRoster ne ke left right inputs
guardInputRoster ne left right inputs a9 = pack
  (o20AcceptedChronologyPairing ne left right (generatedGenerationBijection inputs) (generatedRegistrationTree inputs))
  where
    0 pack : (births : O20PairedNativeChronologies name key world error value ne (generatedGenerationBijection inputs) left right
      (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))) ->
      GuardInputRoster ne ke left right inputs
    pack births = MkGuardInputRoster births (matchedRootProjection (sameExternalInputs inputs))
      (retainedWordsAgree ne (chronologyPairing births) (matchedGeneratedPositions ne left right a9))

||| Interpret one common generated-birth row in the right reference namespace
||| by both actual source occurrences. The match gives the exact component,
||| parent generation and parent-local ordinal, not a conjectured equal stage.
export
0 rightGuardBirthAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : GuardInputRoster ne ke left right inputs) ->
  (event : RegistrationEvent name key world error value) -> Elem event (rightChronology (retainedBirthChronologies roster)) ->
  (peer : RegistrationEvent name key world error value **
    (L3R22RetainedCut ne left peer, L3R22RetainedCut ne right event,
     RegistrationEventMatch (generatedGenerationBijection inputs) peer event))
rightGuardBirthAt (MkGuardInputRoster births _ _) event member =
  case o20ChronologyRightCovered (chronologyPairing births) event member of
    (peer ** (present, matched)) => (peer ** (l3r22LocateRetainedCut (leftChronologyScan births) peer present,
      l3r22LocateRetainedCut (rightChronologyScan births) event member, matched))
