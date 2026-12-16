module DGamma.CP5CanonicalTransientMacroRepair

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalRootLifetime
import DGamma.CP5CanonicalTransientBirthOrder
import Decidable.Equality

%default total
%unbound_implicits off

private
TransientAction : Type
TransientAction = Action Nat Bool (const Unit) Unit Unit

private
seedWord : List TransientAction
seedWord = [OInsert 0 Root transientParent]

private
placeBefore : List TransientAction
placeBefore = [LBegin 0, OInsert 1 (ChildOf 0) reservoir, LAdvance 0, ORetire 1, ORemove 1]

private
rootMacro : List TransientAction
rootMacro = [OInsert 2 Root reservoir, ORetire 2, ORemove 2]

private
lastWord : List TransientAction
lastWord = [OInsert 3 (ChildOf 0) reservoir, LAdvance 0, ORetire 3, ORemove 3]

private
0 rebuildTransient : {seedCut, beforeLoop, afterLoop, final : TransientState} ->
  {seed : Transitions transientStart seedCut} -> {travel : Transitions seedCut beforeLoop} ->
  {originalLoop : Transitions beforeLoop afterLoop} -> {suffix : Transitions afterLoop final} ->
  CanonicalWord transientNames transientKeys seedWord seed ->
  CanonicalWord transientNames transientKeys placeBefore travel ->
  CanonicalWord transientNames transientKeys rootMacro originalLoop ->
  CanonicalWord transientNames transientKeys lastWord suffix ->
  RootLifetime Nat Bool Unit Unit (const Unit) transientNames transientKeys 2 reservoir seedCut ->
  (reordered : Transitions transientStart final ** CanonicalWord transientNames transientKeys (traceWord True) reordered)
rebuildTransient {travel} {final} {suffix} seedLabels travelLabels oldLoop suffixLabels acceptedFront = case rootLifetimeOfWord oldLoop of
  (home, oldLifetime) => case replace {p = \start =>
      (tail : Transitions start final ** CanonicalWord transientNames transientKeys lastWord tail)} home (suffix ** suffixLabels) of
    (newSuffix ** newLabels) => case realizeLegalFront transientNames transientKeys 2 reservoir travel oldLifetime acceptedFront of
      (front ** same) => (_ ** appendCanonicalWords seedLabels
        (appendCanonicalWords (frontWord oldLifetime front same) newLabels))
  where
    0 frontWord : (original : RootLifetime Nat Bool Unit Unit (const Unit) transientNames transientKeys 2 reservoir beforeLoop) ->
      (front : RootLifetime Nat Bool Unit Unit (const Unit) transientNames transientKeys 2 reservoir seedCut) ->
      realizeRootLifetimePlacement (placeRootLifetime transientNames transientKeys 2 reservoir travel original) =
        appendTransitions (rootLifetimeTape front) travel ->
      CanonicalWord transientNames transientKeys (rootMacro ++ placeBefore)
        (realizeRootLifetimePlacement (placeRootLifetime transientNames transientKeys 2 reservoir travel original))
    frontWord original front same = replace {p = CanonicalWord transientNames transientKeys (rootMacro ++ placeBefore)}
      (sym same) (appendCanonicalWords (rootLifetimeWord front) travelLabels)

private
0 macroRepairFromWords : {endA, endB : TransientState} -> {left : Transitions transientStart endA} -> {right : Transitions transientStart endB} ->
  CanonicalWord transientNames transientKeys (traceWord False) left -> CanonicalWord transientNames transientKeys (traceWord True) right ->
  (reordered : Transitions transientStart endA ** CanonicalWord transientNames transientKeys (traceWord True) reordered)
macroRepairFromWords left right =
  case splitCanonicalWord seedWord (placeBefore ++ rootMacro ++ lastWord) left of
    (seedL ** _ ** _ ** (_, seedsL, afterSeedL)) =>
      case splitCanonicalWord placeBefore (rootMacro ++ lastWord) afterSeedL of
        (_ ** _ ** _ ** (_, intervening, afterTravel)) =>
          case splitCanonicalWord rootMacro lastWord afterTravel of
            (_ ** _ ** _ ** (_, oldLifetime, lastLabels)) =>
              case splitCanonicalWord seedWord (rootMacro ++ placeBefore ++ lastWord) right of
                (seedR ** _ ** _ ** (_, seedsR, afterSeedR)) =>
                  case splitCanonicalWord rootMacro (placeBefore ++ lastWord) afterSeedR of
                    (_ ** _ ** _ ** (_, newLifetime, _)) => case rootLifetimeOfWord newLifetime of
                      (_, live) => rebuildTransient seedsL intervening oldLifetime lastLabels
                        (replace {p = RootLifetime Nat Bool Unit Unit (const Unit) transientNames transientKeys 2 reservoir}
                          (sym (canonicalWordSameEnd seedsL seedsR)) live)

||| The failure of all literal adjacent routes does not forbid a common
||| checked execution. Move the root reservation as an entire state loop to
||| the earliest checked cut after its preceding root input. The original
||| suffix and its exact endpoint are retained, and the resulting word is
||| precisely that of the other run with the same split inputs.
export
0 transientMacroRepair :
  (reordered : Transitions transientStart (certifiedFinal (transientTape False)) **
    CanonicalWord transientNames transientKeys (traceWord True) reordered)
transientMacroRepair = macroRepairFromWords {endA = certifiedFinal (transientTape False)} {endB = certifiedFinal (transientTape True)}
  {left = certifiedTrace (transientTape False)} {right = certifiedTrace (transientTape True)}
  (transientWordEvidence False) (transientWordEvidence True)

export
0 repairedTransientEndpointExact : certifiedFinal (transientTape False) = certifiedFinal (transientTape True)
repairedTransientEndpointExact = canonicalWordSameEnd (DPair.snd transientMacroRepair) (transientWordEvidence True)
