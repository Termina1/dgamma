module DGamma.CP5NativeCandidateSiteMap

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5FiniteNameExtensionSpike
import DGamma.CP5NativeCandidateIDs
import DGamma.Metatheory
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

private
record FiniteSitePairs (base : Nat) (ls, rs : List Nat) where
  constructor MkFiniteSitePairs
  pairs : List (Nat, Nat)
  0 uniqueSourceSites : UniqueKeys (map fst pairs)
  0 uniqueTargetSites : UniqueKeys (map snd pairs)
  0 sourceLower : (site : Nat) -> Elem site (map fst pairs) -> LTE base site
  0 targetContents : (site : Nat) -> Elem site (map snd pairs) -> (id : Nat ** (idAtSite rs site = Just id, Elem id ls))
  0 includesSitePair : (a, b, id : Nat) -> idAtSite ls a = Just id -> idAtSite rs b = Just id -> Elem (base + a, b) pairs

private
0 makeSitePairs : (base : Nat) -> (ls, rs : List Nat) -> UniqueKeys ls -> UniqueKeys rs ->
  ((id : Nat) -> Elem id ls -> Elem id rs) -> FiniteSitePairs base ls rs
makeSitePairs base [] rs UniqueNil uniqueR include = MkFiniteSitePairs [] UniqueNil UniqueNil
  (\_, none => void (uninhabited none)) (\_, none => void (uninhabited none)) (\a, b, id, first, second => absent a b id first)
  where
    0 absent : (site, b, id : Nat) -> idAtSite [] site = Just id -> Elem (base + site, b) []
    absent _ _ _ Refl impossible
makeSitePairs base (head :: rest) rs (UniqueCons fresh uniqueL) uniqueR include =
  case selectIDSite rs (include head Here) of
    (there ** found) => extend there found (makeSitePairs (S base) rest rs uniqueL uniqueR (\id, member => include id (There member)))
  where
    0 extend : (there : Nat) -> idAtSite rs there = Just head -> FiniteSitePairs (S base) rest rs -> FiniteSitePairs base (head :: rest) rs
    extend there found suffix = MkFiniteSitePairs ((base, there) :: pairs suffix)
      (UniqueCons (\member => succNotLTEpred (sourceLower suffix base member)) (uniqueSourceSites suffix))
      (UniqueCons (\member => case targetContents suffix there member of
        (id ** (also, later)) => fresh (replace {p = \value => Elem value rest} (sym (justInjective (trans (sym found) also))) later))
        (uniqueTargetSites suffix))
      lower tag complete
      where
        0 lower : (site : Nat) -> Elem site (base :: map fst (pairs suffix)) -> LTE base site
        lower _ Here = reflexive
        lower site (There later) = lteSuccLeft (sourceLower suffix site later)

        0 tag : (site : Nat) -> Elem site (there :: map snd (pairs suffix)) -> (id : Nat ** (idAtSite rs site = Just id, Elem id (head :: rest)))
        tag _ Here = (head ** (found, Here))
        tag site (There later) = case targetContents suffix site later of
          (id ** (seen, inside)) => (id ** (seen, There inside))

        0 complete : (a, b, id : Nat) -> idAtSite (head :: rest) a = Just id -> idAtSite rs b = Just id ->
          Elem (base + a, b) ((base, there) :: pairs suffix)
        complete Z b _ Refl read = replace {p = \row => Elem row ((base, there) :: pairs suffix)}
          (cong2 (,) (sym (plusZeroRightNeutral base)) (sameIDSite rs uniqueR there b found read)) Here
        complete (S a) b id atSource atTarget = There
          (replace {p = \site => Elem (site, b) (pairs suffix)} (plusSuccRightSucc base a)
            (includesSitePair suffix a b id atSource atTarget))
public export
record MatchedPhysicalSites (ls, rs : List Nat) where
  constructor MkMatchedPhysicalSites
  physicalSiteMap : NameBijection Nat
  0 mapsPhysicalSite : (a, b, id : Nat) -> idAtSite ls a = Just id -> idAtSite rs b = Just id -> renameForward physicalSiteMap a = b

||| Shared IDs give a finite permutation of actual physical ordinals. The
||| bijection fixes unused ordinals; those ordinals are never birth coordinates.
export
0 matchPhysicalSites : (ls, rs : List Nat) -> UniqueKeys ls -> UniqueKeys rs ->
  ((id : Nat) -> Elem id ls -> Elem id rs) -> MatchedPhysicalSites ls rs
matchPhysicalSites ls rs uniqueL uniqueR include = case makeSitePairs Z ls rs uniqueL uniqueR include of
  paired => case extendFiniteNames (the (DecEq Nat) %search) (pairs paired) (uniqueSourceSites paired) (uniqueTargetSites paired) of
    MkFiniteNameExtension mapping matched _ => MkMatchedPhysicalSites mapping
      (\a, b, id, first, second => matched a b (includesSitePair paired a b id first second))

public export
moveBirthOrdinal : {name : Type} -> (Nat -> Nat) -> RegistrationGeneration name -> RegistrationGeneration name
moveBirthOrdinal f (MkRegistrationGeneration actor site) = MkRegistrationGeneration actor (f site)

||| Change only the physical birth ordinal, not the raw owner. This is the
||| historical map for literal replay in the common reference namespace.
public export
0 generationThroughSites : {name : Type} -> NameBijection Nat -> RegistrationGenerationBijection name
generationThroughSites mapping = MkRegistrationGenerationBijection
  (moveBirthOrdinal (renameForward mapping)) (moveBirthOrdinal (renameBackward mapping)) undoForward undoBackward
  where
    0 undoForward : (stamp : RegistrationGeneration name) ->
      moveBirthOrdinal (renameBackward mapping) (moveBirthOrdinal (renameForward mapping) stamp) = stamp
    undoForward (MkRegistrationGeneration actor site) = cong (MkRegistrationGeneration actor) (renameLeftInverse mapping site)

    0 undoBackward : (stamp : RegistrationGeneration name) ->
      moveBirthOrdinal (renameForward mapping) (moveBirthOrdinal (renameBackward mapping) stamp) = stamp
    undoBackward (MkRegistrationGeneration actor site) = cong (MkRegistrationGeneration actor) (renameRightInverse mapping site)

public export
record LiteralSiteReplay {name, key, world, error : Type} {value : key -> Type}
  {initial, endL, endR : SystemState name key value world error}
  (left : Transitions initial endL) (right : Transitions initial endR) where
  constructor MkLiteralSiteReplay
  0 literalSiteMap : NameBijection Nat
  0 locatedPeer : {act : Action name key value world error} -> (source : LocatedActionOccurrence act left) ->
    (target : LocatedActionOccurrence act right ** renameForward literalSiteMap (locatedActionOrdinal source) = locatedActionOrdinal target)
  0 locatedPeerBack : {act : Action name key value world error} -> (target : LocatedActionOccurrence act right) ->
    (source : LocatedActionOccurrence act left ** renameBackward literalSiteMap (locatedActionOrdinal target) = locatedActionOrdinal source)

private
0 replaySiteCoordinates :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  (matched : NativeCandidateIDs ne ke left right) -> MatchedPhysicalSites (ownedIDsL matched) (ownedIDsR matched)
replaySiteCoordinates matched = matchPhysicalSites (ownedIDsL matched) (ownedIDsR matched) (distinctIDsL matched)
  (distinctIDsR matched) (leftIDsInRight matched)

||| Realize the occurrence-ID bijection at every actual checked edge,
||| without claiming that the physical reordering was an adjacent replay.
export
0 literalSiteReplayFromIDs :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  NativeCandidateIDs ne ke left right -> LiteralSiteReplay left right
literalSiteReplayFromIDs {name} {key} {world} {error} {value} matched = MkLiteralSiteReplay (physicalSiteMap sites) forward backward
  where
    0 sites : MatchedPhysicalSites (ownedIDsL matched) (ownedIDsR matched)
    sites = replaySiteCoordinates matched

    0 forward : {act : Action name key value world error} -> (origin : LocatedActionOccurrence act left) ->
      (target : LocatedActionOccurrence act right ** renameForward (physicalSiteMap sites) (locatedActionOrdinal origin) = locatedActionOrdinal target)
    forward origin = case candidateIDPeer matched origin of
      (target ** id ** (atL, atR)) => (target ** mapsPhysicalSite sites (locatedActionOrdinal origin) (locatedActionOrdinal target) id atL atR)

    0 backward : {act : Action name key value world error} -> (target : LocatedActionOccurrence act right) ->
      (origin : LocatedActionOccurrence act left ** renameBackward (physicalSiteMap sites) (locatedActionOrdinal target) = locatedActionOrdinal origin)
    backward target = case candidateIDPeerBack matched target of
      (origin ** id ** (atR, atL)) => (origin ** trans
        (cong (renameBackward (physicalSiteMap sites)) (sym (mapsPhysicalSite sites (locatedActionOrdinal origin) (locatedActionOrdinal target) id atL atR)))
        (renameLeftInverse (physicalSiteMap sites) (locatedActionOrdinal origin)))

||| Expose the very same physical permutation for any shared ID read at
||| its two exact sites, including proofs obtained by an independent decoder.
export
0 literalSiteReplayMapsIDs :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  (matched : NativeCandidateIDs ne ke left right) -> (from, to, id : Nat) ->
  idAtSite (ownedIDsL matched) from = Just id -> idAtSite (ownedIDsR matched) to = Just id ->
  renameForward (literalSiteMap (literalSiteReplayFromIDs matched)) from = to
literalSiteReplayMapsIDs matched from to id atL atR = mapsPhysicalSite (replaySiteCoordinates matched) from to id atL atR
