module DGamma.CP5CanonicalRetainedInputs

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5CanonicalInputRoster
import DGamma.CP5CanonicalControlSites
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5L3R22LocateRetainedCut
import DGamma.CP5L3R22IndexPrefix
import DGamma.CP5L3R24EmptyScanStampOwner
import DGamma.CP5L3R13ReifyControlPacket
import DGamma.CP5L3R36NativeActionOccurs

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

export
0 stampOccurs : {name, key, world, error : Type} -> {value : key -> Type} ->
  {events : List (RegistrationEvent name key world error value)} -> {event : RegistrationEvent name key world error value} ->
  Elem event events -> Elem (eventChildGeneration event) (birthStamps events)
stampOccurs Here = Here
stampOccurs (There rest) = There (stampOccurs rest)

export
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

public export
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

public export
selectOne : {a : Type} -> Bool -> a -> List a
selectOne False _ = []
selectOne True value = [value]

public export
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

public export
controlRank : {name : Type} -> (Bool, RegistrationGeneration name) -> Nat
controlRank (remove, stamp) = let site = generationBirthOrdinal stamp in
  (site + site) + (if remove then 1 else 0)

public export
insertControl : {name : Type} -> (Bool, RegistrationGeneration name) ->
  List (Bool, RegistrationGeneration name) -> List (Bool, RegistrationGeneration name)
insertControl row [] = [row]
insertControl row (head :: tail) = if controlRank row <= controlRank head
  then row :: head :: tail else head :: insertControl row tail

||| Assign control IDs by reference birth ordinal and control kind. Identical
||| kind/generation rows are counted with multiplicity; swapping identical
||| copies cannot change the alphabet. An occurrence's own control ordinal
||| only authenticates that copy and does not determine its priority.
public export
0 referenceControlRows : {name : Type} -> List (Bool, RegistrationGeneration name) -> List (Bool, RegistrationGeneration name)
referenceControlRows [] = []
referenceControlRows (head :: tail) = insertControl head (referenceControlRows tail)

private
0 insertedControlSource : {name : Type} -> {x : (Bool, RegistrationGeneration name)} ->
  (row : (Bool, RegistrationGeneration name)) -> (rows : List (Bool, RegistrationGeneration name)) ->
  Elem x (insertControl row rows) -> Elem x (row :: rows)
insertedControlSource row [] present = present
insertedControlSource row (head :: tail) member with (controlRank row <= controlRank head)
  insertedControlSource row (head :: tail) member | True = member
  insertedControlSource row (head :: tail) Here | False = There Here
  insertedControlSource row (head :: tail) (There later) | False = case insertedControlSource row tail later of
    Here => Here
    There found => There (There found)

export
0 referenceControlSource : {name : Type} -> {x : (Bool, RegistrationGeneration name)} ->
  (rows : List (Bool, RegistrationGeneration name)) -> Elem x (referenceControlRows rows) -> Elem x rows
referenceControlSource [] member = member
referenceControlSource (head :: tail) member = case insertedControlSource head (referenceControlRows tail) member of
  Here => Here
  There later => There (referenceControlSource tail later)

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
  0 retainedControlPairing : GeneratedOrchestrationPaired name key world error value ne left right (generatedGenerationBijection inputs)

||| The retained births determine which paired current generations are in
||| scope. Cross-generation control chronology is not part of this roster.
export
0 guardInputRoster : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {initial, endL, endR : SystemState name key value world error} ->
  (left : Transitions initial endL) -> (right : Transitions initial endR) ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  GeneratedOrchestrationPaired name key world error value ne left right (generatedGenerationBijection inputs) ->
  GuardInputRoster ne ke left right inputs
guardInputRoster ne left right inputs a9 = MkGuardInputRoster
  (o20AcceptedChronologyPairing ne left right (generatedGenerationBijection inputs) (generatedRegistrationTree inputs))
  (matchedRootProjection (sameExternalInputs inputs)) a9

||| Strict A9 remains sufficient to give a stronger, chronological equation.
||| The common search does not use this equation.
export
0 strictRetainedControlChain : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {initial, endL, endR : SystemState name key value world error} ->
  (left : Transitions initial endL) -> (right : Transitions initial endR) ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  (a9 : GeneratedOrchestrationMatched name key world error value ne left right (generatedGenerationBijection inputs)) ->
  (roster : GuardInputRoster ne ke left right inputs) ->
  retainedControlWord ne (birthStamps (leftChronology (retainedBirthChronologies roster)))
    (generationForward (generatedGenerationBijection inputs)) (l3r13ControlRoster ne 0 [] left) =
  retainedControlWord ne (birthStamps (rightChronology (retainedBirthChronologies roster))) id (l3r13ControlRoster ne 0 [] right)
strictRetainedControlChain ne left right inputs a9 (MkGuardInputRoster births _ _) =
  retainedWordsAgree ne (chronologyPairing births) (matchedGeneratedPositions ne left right a9)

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

private
0 splitElemRetained : {a : Type} -> {x : a} -> (left : List a) -> {right : List a} ->
  Elem x (left ++ right) -> Either (Elem x left) (Elem x right)
splitElemRetained [] member = Right member
splitElemRetained (_ :: _) Here = Left Here
splitElemRetained (_ :: rest) (There later) = case splitElemRetained rest later of
  Left found => Left (There found)
  Right found => Right found

||| Filtering closing generations cannot invent a control slot. Recover the
||| original physical site before interpreting the stamp's raw name.
export
0 retainedControlSite : {name : Type} -> (ne : DecEq name) -> (roster : List (RegistrationGeneration name)) ->
  (observed : List (Nat, Bool, RegistrationGeneration name)) -> {kind : Bool} -> {stamp : RegistrationGeneration name} ->
  Elem (kind, stamp) (retainedControlWord ne roster id observed) ->
  (site : Nat ** Elem (site, kind, stamp) observed)
retainedControlSite ne roster [] none = void (uninhabited none)
retainedControlSite ne roster ((site, removal, generation) :: rest) {kind} {stamp} member =
  case splitElemRetained (retainedHead ne roster id (site, removal, generation)) member of
    Right later => case retainedControlSite ne roster rest later of
      (there ** appears) => (there ** There appears)
    Left current => read (inStamps @{ne} generation roster) Refl current
  where
    0 read : (kept : Bool) -> inStamps @{ne} generation roster = kept ->
      Elem (kind, stamp) (retainedHead ne roster id (site, removal, generation)) ->
      (there : Nat ** Elem (there, kind, stamp) ((site, removal, generation) :: rest))
    read False absent present = void (uninhabited (replace {p = \flag => Elem (kind, stamp) (selectOne flag (removal, generation))} absent present))
    read True seen present = atSingleton (replace {p = \flag => Elem (kind, stamp) (selectOne flag (removal, generation))} seen present)
      where
        0 atSingleton : {x : (Bool, RegistrationGeneration name)} -> Elem x [(removal, generation)] ->
          (there : Nat ** Elem (there, x) ((site, removal, generation) :: rest))
        atSingleton Here = (site ** Here)
        atSingleton (There empty) = void (uninhabited empty)

private
0 retainedCutOccurrence : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {start, cut, end : SystemState name key value world error} ->
  {source : Transitions start end} -> {tail : Transitions cut end} -> {site : Nat} -> {index : RegistrationIndexState name} ->
  {action : Action name key value world error} ->
  L3R22IndexPrefix ne source tail site index -> ActionOccurs action tail -> ActionOccurs action source
retainedCutOccurrence (L3R22AtOrigin _) member = member
retainedCutOccurrence (L3R22PastOrdinary _ step tail _ _ prior) member = retainedCutOccurrence prior (ActionOccursLater step tail member)
retainedCutOccurrence (L3R22PastRetained step tail _ _ prior) member = retainedCutOccurrence prior (ActionOccursLater step tail member)
retainedCutOccurrence (L3R22PastDeleted step tail _ _ prior) member = retainedCutOccurrence prior (ActionOccursLater step tail member)

export
0 retainedBirthActionOccurs : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {first, end : SystemState name key value world error} -> {trace : Transitions first end} ->
  {event : RegistrationEvent name key world error value} -> L3R22RetainedCut ne trace event ->
  ActionOccurs (OInsert (eventChild event) (ChildOf (eventParent event)) (eventComponent event)) trace
retainedBirthActionOccurs (MkL3R22RetainedCut _ _ _ _ edge rest prior exact _ _) =
  retainedCutOccurrence prior (ActionOccursHere edge rest exact)

private
0 packetOwnerOccurs : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {first, end : SystemState name key value world error} -> {trace : Transitions first end} ->
  (event : LocatedGeneratedOrchestration name key world error value ne trace) ->
  ActionOccurs (generatedOrchestrationAction name key world error value (generatedRemoval event) (generationName (generatedCurrent event))) trace
packetOwnerOccurs {name} {key} {world} {error} {value} {trace} event = replace
  {p = \actor => ActionOccurs (generatedOrchestrationAction name key world error value (generatedRemoval event) actor) trace}
  (sym (l3r24EmptyScanStampOwner (generatedScan event) (generatedActor event) (generatedCurrent event) (generatedCurrentExact event)))
  (l3r36NativeActionOccurs (generatedOccurrence event))

||| The canonical control action uses the generation's raw name; its packet
||| stamp is proved to carry exactly the native ORetire/ORemove lookup key.
export
0 retainedControlActionOccurs : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {first, end : SystemState name key value world error} -> (trace : Transitions first end) ->
  (stamps : List (RegistrationGeneration name)) -> {kind : Bool} -> {stamp : RegistrationGeneration name} ->
  Elem (kind, stamp) (retainedControlWord ne stamps id (l3r13ControlRoster ne 0 [] trace)) ->
  ActionOccurs (generatedOrchestrationAction name key world error value kind (generationName stamp)) trace
retainedControlActionOccurs {name} {key} {world} {error} {value} ne trace stamps member =
  case retainedControlSite ne stamps (l3r13ControlRoster ne 0 [] trace) member of
    (site ** appears) => case l3r13ReifyControlPacket ne trace appears of
      (event ** exact) => replace {p = actionAt} exact (packetOwnerOccurs event)
  where
    0 actionAt : (Nat, Bool, RegistrationGeneration name) -> Type
    actionAt (_, remove, generation) = ActionOccurs (generatedOrchestrationAction name key world error value remove (generationName generation)) trace

public export
tick : Bool -> Nat -> Nat
tick True n = S n
tick False n = n

public export
0 countControl : {name : Type} -> (ne : DecEq name) -> (kind : Bool) -> (stamp : RegistrationGeneration name) ->
  List (Bool, RegistrationGeneration name) -> Nat
countControl ne kind stamp [] = Z
countControl ne kind stamp ((seen, current) :: rest) =
  tick (thisPacket ne kind stamp seen current) (countControl ne kind stamp rest)

private
0 countedInsertion : {name : Type} -> (ne : DecEq name) -> (kind : Bool) -> (stamp : RegistrationGeneration name) ->
  (row : (Bool, RegistrationGeneration name)) -> (rows : List (Bool, RegistrationGeneration name)) ->
  countControl ne kind stamp (insertControl row rows) = countControl ne kind stamp (row :: rows)
countedInsertion ne kind stamp (removal, generation) [] = Refl
countedInsertion ne kind stamp (removal, generation) ((seen, current) :: tail) with (controlRank (removal, generation) <= controlRank (seen, current))
  countedInsertion ne kind stamp (removal, generation) ((seen, current) :: tail) | True = Refl
  countedInsertion ne kind stamp (removal, generation) ((seen, current) :: tail) | False =
    swapCount (thisPacket ne kind stamp removal generation) Refl (thisPacket ne kind stamp seen current) Refl
  where
    0 swapCount : (atRow : Bool) -> thisPacket ne kind stamp removal generation = atRow ->
      (atHead : Bool) -> thisPacket ne kind stamp seen current = atHead ->
      countControl ne kind stamp ((seen, current) :: insertControl (removal, generation) tail) =
      countControl ne kind stamp ((removal, generation) :: (seen, current) :: tail)
    swapCount True addRow True addHead = rewrite countedInsertion ne kind stamp (removal, generation) tail in
      rewrite addHead in rewrite addRow in Refl
    swapCount True addRow False skipHead = rewrite countedInsertion ne kind stamp (removal, generation) tail in
      rewrite skipHead in rewrite addRow in Refl
    swapCount False skipRow True addHead = rewrite countedInsertion ne kind stamp (removal, generation) tail in
      rewrite addHead in rewrite skipRow in Refl
    swapCount False skipRow False skipHead = rewrite countedInsertion ne kind stamp (removal, generation) tail in
      rewrite skipHead in rewrite skipRow in Refl

||| Ranking controls by birth and kind never changes the multiplicity of a
||| matched current generation's individual command kind.
export
0 referenceControlCount : {name : Type} -> (ne : DecEq name) -> (kind : Bool) -> (stamp : RegistrationGeneration name) ->
  (rows : List (Bool, RegistrationGeneration name)) ->
  countControl ne kind stamp (referenceControlRows rows) = countControl ne kind stamp rows
referenceControlCount ne kind stamp [] = Refl
referenceControlCount ne kind stamp ((seen, current) :: rest) =
  trans (countedInsertion ne kind stamp (seen, current) (referenceControlRows rest))
    (cong (tick (thisPacket ne kind stamp seen current)) (referenceControlCount ne kind stamp rest))

private
0 retainedByMembership : {name : Type} -> (ne : DecEq name) -> (stamp : RegistrationGeneration name) ->
  (roster : List (RegistrationGeneration name)) -> Elem stamp roster -> inStamps @{ne} stamp roster = True
retainedByMembership ne stamp roster member with (isElem @{%search} stamp roster)
  retainedByMembership ne stamp roster member | Yes _ = Refl
  retainedByMembership ne stamp roster member | No absent = void (absent member)

||| Filtering closing generations and then assigning deterministic control
||| IDs preserves the exact number of scan sites of each retained kind/stamp.
export
0 retainedScanControlCount : {name : Type} -> (ne : DecEq name) -> (kind : Bool) -> (stamp : RegistrationGeneration name) ->
  (roster : List (RegistrationGeneration name)) -> Elem stamp roster -> (rows : List (Nat, Bool, RegistrationGeneration name)) ->
  countControl ne kind stamp (retainedControlWord ne roster id rows) = length (stampedControlPositions ne kind stamp rows)
retainedScanControlCount ne kind stamp roster inRoster [] = Refl
retainedScanControlCount {name} ne kind stamp roster inRoster ((site, observed, current) :: rest) =
  caseMatch (thisPacket ne kind stamp observed current) Refl
  where
    0 caseMatch : (seen : Bool) -> thisPacket ne kind stamp observed current = seen ->
      countControl ne kind stamp (retainedControlWord ne roster id ((site, observed, current) :: rest)) =
      length (stampedControlPositions ne kind stamp ((site, observed, current) :: rest))
    caseMatch True matched =
      rewrite retainedByMembership ne current roster
        (replace {p = \generation => Elem generation roster} (sym (cong snd (packetReflect ne kind observed stamp current matched))) inRoster) in
      rewrite matched in cong S (retainedScanControlCount ne kind stamp roster inRoster rest)
    caseMatch False other = chooseKept (inStamps @{ne} current roster) Refl
      where
        0 chooseKept : (kept : Bool) -> inStamps @{ne} current roster = kept ->
          countControl ne kind stamp (retainedControlWord ne roster id ((site, observed, current) :: rest)) =
          length (stampedControlPositions ne kind stamp ((site, observed, current) :: rest))
        chooseKept False omitted = rewrite omitted in rewrite other in retainedScanControlCount ne kind stamp roster inRoster rest
        chooseKept True kept = rewrite kept in rewrite other in retainedScanControlCount ne kind stamp roster inRoster rest

private
0 retainedByFlag : {name : Type} -> (ne : DecEq name) -> (stamp : RegistrationGeneration name) ->
  (roster : List (RegistrationGeneration name)) -> inStamps @{ne} stamp roster = True -> Elem stamp roster
retainedByFlag ne stamp roster seen with (isElem @{%search} stamp roster)
  retainedByFlag ne stamp roster seen | Yes here = here
  retainedByFlag ne stamp roster Refl | No _ impossible

||| The current-generation stamp of a reference control really belongs to
||| the retained birth roster. Dropped generations cannot regain an ID when
||| sorting the control occurrences.
export
0 retainedControlStampListed : {name : Type} -> (ne : DecEq name) -> (roster : List (RegistrationGeneration name)) ->
  (rows : List (Nat, Bool, RegistrationGeneration name)) -> {query : (Bool, RegistrationGeneration name)} ->
  Elem query (retainedControlWord ne roster id rows) -> Elem (snd query) roster
retainedControlStampListed ne roster [] none = void (uninhabited none)
retainedControlStampListed ne roster ((site, removal, generation) :: rest) {query} member =
  case splitElemRetained (retainedHead ne roster id (site, removal, generation)) member of
    Right later => retainedControlStampListed ne roster rest later
    Left first => inspect (inStamps @{ne} generation roster) Refl first
  where
    0 inspect : (seen : Bool) -> inStamps @{ne} generation roster = seen ->
      Elem query (retainedHead ne roster id (site, removal, generation)) -> Elem (snd query) roster
    inspect False missing present = void (uninhabited (replace
      {p = \flag => Elem query (selectOne flag (removal, generation))} missing present))
    inspect True yes present = one (replace {p = \flag => Elem query (selectOne flag (removal, generation))} yes present)
      where
        0 one : {entry : (Bool, RegistrationGeneration name)} -> Elem entry [(removal, generation)] -> Elem (snd entry) roster
        one Here = retainedByFlag ne generation roster yes
        one (There none) = void (uninhabited none)

||| The paired left cut returned by the catalogue readback refers to a row
||| of its actual authenticated input word.
export
0 rightGuardBirthPeerMember : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : GuardInputRoster ne ke left right inputs) ->
  (event : RegistrationEvent name key world error value) -> (member : Elem event (rightChronology (retainedBirthChronologies roster))) ->
  Elem (fst (rightGuardBirthAt roster event member)) (leftChronology (retainedBirthChronologies roster))
rightGuardBirthPeerMember (MkGuardInputRoster births _ _) event member with (o20ChronologyRightCovered (chronologyPairing births) event member)
  rightGuardBirthPeerMember (MkGuardInputRoster births _ _) event member | (peer ** (present, matched)) = present
