module DGamma.R221PairReadStamp

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R221PhysicalOccurrence

%default total
%unbound_implicits off

||| Reverse stamp equations from the actual inverse coordinate and the
||| forward stamp law. The supplied target is relabeled only by the name
||| inverse; its state indices and physical position remain untouched.
export
0 r221ReverseStamp :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, leftEnd, rightEnd : SystemState name key value world error} ->
  (ab : Transitions first leftEnd) -> (ba : Transitions first rightEnd) ->
  (names : NameBijection name) -> (positions : NameBijection Nat) ->
  (stamps : RegistrationGenerationBijection name) ->
  ({selected : name} -> {sourceParent, targetParent : Parent name} -> {c : Component key value world error} ->
    (source : LocatedActionOccurrence (OInsert selected sourceParent c) ab) ->
    (target : LocatedActionOccurrence (OInsert (renameForward names selected) targetParent c) ba) ->
    locatedActionOrdinal target = renameForward positions (locatedActionOrdinal source) ->
    (generationForward stamps (locatedRegistrationGeneration source) = locatedRegistrationGeneration target,
     generationBackward stamps (locatedRegistrationGeneration target) = locatedRegistrationGeneration source)) ->
  {n : name} -> {abParent, baParent : Parent name} -> {component : Component key value world error} ->
  (target : LocatedActionOccurrence (OInsert n baParent component) ba) ->
  (source : LocatedActionOccurrence (OInsert (renameBackward names n) abParent component) ab) ->
  locatedActionOrdinal source = renameBackward positions (locatedActionOrdinal target) ->
  (generationBackward stamps (locatedRegistrationGeneration target) = locatedRegistrationGeneration source,
   generationForward stamps (locatedRegistrationGeneration source) = locatedRegistrationGeneration target)
r221ReverseStamp ab ba names positions stamps certify {n} {baParent} {component} target source inverseAt =
  case r221RelabelLocation ba target
    (cong (\owner => OInsert owner baParent component) (sym (renameRightInverse names n))) of
    (lifted ** (atLifted, _)) => case certify source lifted
      (trans atLifted (sym (trans (cong (renameForward positions) inverseAt)
        (renameRightInverse positions (locatedActionOrdinal target))))) of
      (forward, backward) =>
        (trans (cong (generationBackward stamps) (sym (sameStamp lifted atLifted))) backward,
         trans forward (sameStamp lifted atLifted))
  where
    0 sameStamp : (lifted : LocatedActionOccurrence
      (OInsert (renameForward names (renameBackward names n)) baParent component) ba) ->
      locatedActionOrdinal lifted = locatedActionOrdinal target ->
      locatedRegistrationGeneration lifted = locatedRegistrationGeneration target
    sameStamp lifted atLifted =
      trans (cong (\owner => MkRegistrationGeneration owner (locatedActionOrdinal lifted))
        (renameRightInverse names n)) (cong (MkRegistrationGeneration n) atLifted)
