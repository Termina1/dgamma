module DGamma.R253FiveGrammarDecision

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R224LegacySyntax
import DGamma.R227EmptyRootSyntax
import DGamma.R248CheckLegacyBlocks
import DGamma.R250NativeCuts
import DGamma.R251ReadJust
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R253FiveLegacyVerdict
import DGamma.R253ReturnedBodyGrammar
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect each reached window in the actual R248 guard order. On
||| refusal return the precise rejected body, its semantic empty-wrapper
||| acceptance, and the original checker equation. Otherwise return the
||| checker-owned legacy witness, not a separately supplied one.
public export
0 r253FiveGrammarDecision :
  {initial, final : SystemState Nat R45Key R45Value Unit String} -> {tape : Transitions initial final} ->
  ActionRegistrationReplayCorrespondence Nat R45Key Unit String R45Value r252TripleTape tape ->
  (blocks : ActorBlockDecomposition Nat R45Key Unit String R45Value r45NameEq r45KeyEq [0,3,2,1,4] tape) ->
  Either ((actor : Nat ** member : Elem actor [0,3,2,1,4] **
    (legacyBodySyntax (blockActorOnly (decomposedBlock blocks actor member)) = False,
     legacyEmptyWrapperSyntax (blockActorOnly (decomposedBlock blocks actor member)) = True)),
    r248CheckLegacyBlocks blocks = Nothing)
    (legacy : ((actor : Nat) -> (member : Elem actor [0,3,2,1,4]) -> LegacyActorOnly actor
       (blockBody (decomposedBlock blocks actor member))) ** r248CheckLegacyBlocks blocks = Just legacy)
r253FiveGrammarDecision origins blocks =
  case snd (r253ReturnedBodyGrammar origins (decomposedBlock blocks 4 (There (There (There (There Here)))))) of
    Right (refused, semanticallyLegacy) => Left ((4 ** (There (There (There (There Here)))) ** (refused, semanticallyLegacy)),
      none (r248CheckLegacyBlocks blocks) (trans (r253FiveLegacyVerdict blocks) (rewrite refused in Refl)))
    Left fourOK =>
      case snd (r253ReturnedBodyGrammar origins (decomposedBlock blocks 1 (There (There (There Here))))) of
        Right (refused, semanticallyLegacy) => Left ((1 ** (There (There (There Here))) ** (refused, semanticallyLegacy)),
          none (r248CheckLegacyBlocks blocks) (trans (r253FiveLegacyVerdict blocks) (rewrite fourOK in rewrite refused in Refl)))
        Left oneOK =>
          case snd (r253ReturnedBodyGrammar origins (decomposedBlock blocks 2 (There (There Here)))) of
            Right (refused, semanticallyLegacy) => Left ((2 ** (There (There Here)) ** (refused, semanticallyLegacy)),
              none (r248CheckLegacyBlocks blocks) (trans (r253FiveLegacyVerdict blocks) (rewrite fourOK in rewrite oneOK in rewrite refused in Refl)))
            Left twoOK =>
              case snd (r253ReturnedBodyGrammar origins (decomposedBlock blocks 3 (There Here))) of
                Right (refused, semanticallyLegacy) => Left ((3 ** (There Here) ** (refused, semanticallyLegacy)),
                  none (r248CheckLegacyBlocks blocks) (trans (r253FiveLegacyVerdict blocks) (rewrite fourOK in rewrite oneOK in rewrite twoOK in rewrite refused in Refl)))
                Left childOK =>
                  case snd (r253ReturnedBodyGrammar origins (decomposedBlock blocks 0 Here)) of
                    Right (refused, semanticallyLegacy) => Left ((0 ** Here ** (refused, semanticallyLegacy)),
                      none (r248CheckLegacyBlocks blocks) (trans (r253FiveLegacyVerdict blocks) (rewrite fourOK in rewrite oneOK in rewrite twoOK in rewrite childOK in rewrite refused in Refl)))
                    Left parentOK => Right (
                      r251ReadJust (r248CheckLegacyBlocks blocks) (trans (r253FiveLegacyVerdict blocks)
                        (rewrite fourOK in rewrite oneOK in rewrite twoOK in rewrite childOK in rewrite parentOK in Refl)))
  where
    0 none : {item : Type} -> (seen : Maybe item) -> isJust seen = False -> seen = Nothing
    none Nothing no = Refl
    none (Just _) no = case no of Refl impossible
