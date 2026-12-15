module DGamma.CP5L3R34RightRootAnchor

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R12CertifyExternalRoster
import DGamma.CP5L3R12ExternalInputWord
import DGamma.CP5L3R12ExternalRosterReadback
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17ExternalBirth
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33RetiredFork
import DGamma.CP5L3R34RightCursor
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Only the first external input is identified. Keep the actual external
||| tail opaque; do not normalize or cancel an exact whole right roster.
public export
0 l3r34RightRootAnchor : L3R17ExternalBirth l3r34RightCursor 0 0 0 (l3r7FixtureComponent 1)
l3r34RightRootAnchor = firstRoot l3r34RightCursor
  where
    0 firstRoot : {end : SystemState Nat Void (const Unit) Unit Void} ->
      {ops : List (Action Nat Void (const Unit) Unit Void)} ->
      (origin : L3R15Cursor (the (DecEq Nat) %search) (the (DecEq Void) %search)
        (OInsert 0 Root (l3r7FixtureComponent 1) :: ops) end) ->
      L3R17ExternalBirth origin 0 0 0 (l3r7FixtureComponent 1)
    firstRoot (MkL3R15Cursor first _ native@(L3R7CheckedNext {middle} _ tag checked _ tail _)) =
      rootAt first middle (Fired (the (DecEq Nat) %search) (the (DecEq Void) %search)
        (OInsert 0 Root (l3r7FixtureComponent 1)) tag checked) Refl tail native
      where
        0 rootAt : (source, after : SystemState Nat Void (const Unit) Unit Void) ->
          (edge : Transition source after) ->
          (0 act : transitionAction edge = OInsert 0 Root (l3r7FixtureComponent 1)) ->
          (rest : Transitions after end) ->
          (native : L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search)
            (OInsert 0 Root (l3r7FixtureComponent 1) :: ops) (MoreTransitions edge rest)) ->
          L3R17ExternalBirth (MkL3R15Cursor source (MoreTransitions edge rest) native)
            0 0 0 (l3r7FixtureComponent 1)
        rootAt source after edge act rest native =
          MkL3R17ExternalBirth (MkLocatedActionOccurrence source after NoTransitions edge rest act Refl) Refl
            ((0, OInsert 0 Root (l3r7FixtureComponent 1)) ::
              l3r12ExternalRosterReadback (the (DecEq Nat) %search) 1 rest)
            (L3R12ExternalKeep (OInsert 0 Root (l3r7FixtureComponent 1)) edge rest (RootInsertStep act) act
              (l3r12CertifyExternalRoster (the (DecEq Nat) %search) 1 rest)) Here Refl
