module DGamma.L2R112LiteralPayloadDeterministic

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R108ReachedCore
import DGamma.L2R109ReplayedSuffix
import DGamma.L2R109WholeRelocation
import DGamma.L2R110CertifiedWholeRelocation
import DGamma.L2R111CertifiedPayloadWhole
import DGamma.L2R111DiscoverRequestedPayload
import DGamma.L2R111RequestedPayloadResult
import DGamma.L2R111RequestedPayloadSuccess
import DGamma.L2R112NativeInput
import DGamma.L2R112AdvanceNative
import DGamma.L2R112RequestPayload
import DGamma.L2R112LiteralPayloadStep

%default total
%unbound_implicits off

||| First use the actual original Child on the first step to align the
||| ordinal. Then observe the successor of the very same literal R111
||| result. Equality is of the full native input (including its production
||| availability), not a cancellation principle for proof fields.
export
0 literalPayloadDeterministic : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
  {initial : SystemState name key value world error} -> {0 source, leftEnd, rightEnd : NativeInput initialName initialKey initial} ->
  {0 left, right : Nat} -> LiteralPayloadStep ne ke owner child source left leftEnd ->
  LiteralPayloadStep ne ke owner child source right rightEnd -> (left = right, leftEnd = rightEnd)
literalPayloadDeterministic {ne} {ke} {owner} {child} {source} {left} {right}
    first@(LiteralPayloadMove _ _ firstHit _) second@(LiteralPayloadMove _ _ secondHit _) =
  (sym align, atSame first
    (replace {p = \slot => LiteralPayloadStep ne ke owner child source slot (advanceNative source secondHit)} align second))
  where
    0 align : right = left
    align = trans (necessaryAtAnyChildBirth secondHit (ChildOf owner)
      (selectedChild (movedCore (relocation (certificate (landed firstHit))))) (originalSelectedChild firstHit))
      (sym (queryAfterSelected firstHit))

    0 atSame : {0 l, r : NativeInput initialName initialKey initial} ->
      LiteralPayloadStep ne ke owner child source left l -> LiteralPayloadStep ne ke owner child source left r -> l = r
    atSame (LiteralPayloadMove _ _ _ lread) (LiteralPayloadMove _ _ _ rread) =
      inject (cong returned (trans (sym lread) rread))
      where
        0 returned : RequestedPayloadResult ne ke initialName initialKey owner child (availability source) left ->
          Maybe (NativeInput initialName initialKey initial)
        returned (RequestedReached _ _ accepted) = Just (advanceNative source accepted)
        returned _ = Nothing

        0 inject : {0 a : Type} -> {0 l, r : a} -> (0 read : Just l = Just r) -> l = r
        inject Refl = Refl
