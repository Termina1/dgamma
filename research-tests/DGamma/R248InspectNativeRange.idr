module DGamma.R248InspectNativeRange

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R221BABlockShape
import DGamma.R247InspectInlineAttachedOwner
import Decidable.Equality

%default total
%unbound_implicits off

||| Cut a native range and dispatch the independent inline inspector. The
||| opening and forced birth must be real heads of their respective slices.
||| The name and payload of the root come from that birth, not an old block.
public export
0 r248InspectNativeRange :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  (start, coreSize, controlSize : Nat) ->
  {initial, end : SystemState name key value world error} ->
  (tape : Transitions initial end) ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  Maybe (LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape)
r248InspectNativeRange {name} {key} {world} {error} {value} nameEq keyEq owner start coreSize controlSize tape aligned =
  case r221SplitNative start tape of
    (pre ** prior ** suffix ** split) =>
      begin prior suffix split (snd (alignedAppendSplit prior suffix
        (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym split) aligned)))
  where
    0 inside : {pre, opened : SystemState name key value world error} ->
      (prior : Transitions initial pre) -> (opening : BeginStep nameEq keyEq owner pre opened) ->
      (rest : Transitions opened end) ->
      appendTransitions prior (MoreTransitions (beginTransition opening) rest) = tape ->
      AlignedTransitions name key world error value nameEq keyEq rest ->
      Maybe (LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape)
    inside prior opening rest split tailAligned = case r221SplitNative coreSize rest of
      (_ ** _ ** NoTransitions ** _) => Nothing
      (_ ** core ** MoreTransitions birth tail ** coreSplit) =>
        root prior opening rest split tailAligned core birth tail coreSplit (transitionAction birth) Refl
      where
        0 root : {cut, born : SystemState name key value world error} ->
          (earlier : Transitions initial pre) -> (openedBy : BeginStep nameEq keyEq owner pre opened) ->
          (body : Transitions opened end) ->
          appendTransitions earlier (MoreTransitions (beginTransition openedBy) body) = tape ->
          AlignedTransitions name key world error value nameEq keyEq body ->
          (core : Transitions opened cut) -> (birth : Transition cut born) -> (tail : Transitions born end) ->
          appendTransitions core (MoreTransitions birth tail) = body ->
          (action : Action name key value world error) -> transitionAction birth = action ->
          Maybe (LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape)
        root earlier openedBy body whole bodyAligned core birth tail beforeRoot (OInsert n Root component) label =
          case r221SplitNative controlSize tail of
            (_ ** controls ** later ** afterBirth) =>
              check earlier openedBy body whole bodyAligned core birth controls later
                (trans (appendTransitionsAssociative core (MoreTransitions birth controls) later)
                  (trans (cong (\suffix => appendTransitions core (MoreTransitions birth suffix)) afterBirth) beforeRoot)) label
          where
            0 check : {stop : SystemState name key value world error} ->
              (earlier : Transitions initial pre) -> (openedBy : BeginStep nameEq keyEq owner pre opened) ->
              (body : Transitions opened end) ->
              appendTransitions earlier (MoreTransitions (beginTransition openedBy) body) = tape ->
              AlignedTransitions name key world error value nameEq keyEq body ->
              (core : Transitions opened cut) -> (birth : Transition cut born) ->
              (controls : Transitions born stop) -> (later : Transitions stop end) ->
              appendTransitions (appendTransitions core (MoreTransitions birth controls)) later = body ->
              transitionAction birth = OInsert n Root component ->
              Maybe (LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape)
            check earlier openedBy body whole bodyAligned core birth controls later bodySplit label =
              r247InspectInlineAttachedOwner nameEq keyEq owner n component earlier openedBy core birth controls later label
                (trans (cong (\suffix => appendTransitions earlier (MoreTransitions (beginTransition openedBy) suffix)) bodySplit) whole)
                (fst (alignedAppendSplit (appendTransitions core (MoreTransitions birth controls)) later
                  (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym bodySplit) bodyAligned)))
        root _ _ _ _ _ _ _ _ _ _ _ = Nothing

    0 begin : {pre : SystemState name key value world error} ->
      (prior : Transitions initial pre) -> (suffix : Transitions pre end) ->
      appendTransitions prior suffix = tape ->
      AlignedTransitions name key world error value nameEq keyEq suffix ->
      Maybe (LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape)
    begin prior _ split (AlignedStep (LBegin acting) LBeginTag equation rest tailAligned) =
      case decEq @{nameEq} acting owner of
        No _ => Nothing
        Yes Refl => inside prior (MkBeginStep equation) rest split tailAligned
    begin _ _ _ _ = Nothing
