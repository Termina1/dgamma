module DGamma.L2R68AttachedScanTrue

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.CP3
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R23ChainWord
import DGamma.L2R64BlockWordSplit
import DGamma.L2R68AttachmentSeedScan
import DGamma.L2R68BundleSeedsPrefix
import DGamma.L2R68ChainWordCount
import DGamma.L2R68ThroughSegment
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Genuine production attachment implies a seed on the actual inclusive
||| prefix ending at the member ordinal. A later seed cannot be counted.
export
0 attachedScanTrue : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {a, b : SystemState name key value world error} ->
  {tape : Transitions a b} -> {act : Action name key value world error} -> {at : Nat} ->
  (attachment : AttachedBundleOccurrence name key world error value ne ke tape act at) ->
  foldl attachmentSeedStep False (take (S at) (chainWord tape)) = True
attachedScanTrue {name} {key} {world} {error} {value} {ne} {ke} {tape} {at} attachment =
  trans (cong (\ls => foldl attachmentSeedStep False (take (S at) ls)) (sym whole))
    (trans (cong (\pos => foldl attachmentSeedStep False (take (S pos) (prior ++ (middle ++ after)))) posExact)
      (trans (throughSegment attachmentSeedStep False prior middle after local within)
        (readNonempty (memberBundle attachment) (memberForced attachment) within)))
  where
    Act : Type
    Act = Action name key value world error

    0 block : LocatedOpenEpisodeBlock name key world error value ne ke (bundleActor attachment) tape
    block = containingBlock attachment

    0 front, opened, prior, core, middle, after : List Act
    front = chainWord (traceBeforeBlock block)
    opened = [LBegin (bundleActor attachment)]
    core = chainWord (memberCore attachment)
    prior = (front ++ opened) ++ core
    middle = chainWord (memberBundle attachment)
    after = chainWord (traceAfterBlock block)

    0 local : Nat
    local = locatedActionOrdinal (bundleOccurrence attachment)

    0 assoc : (xs, ys, zs : List Act) -> (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
    assoc [] ys zs = Refl
    assoc (x :: xs) ys zs = cong (x ::) (assoc xs ys zs)

    0 whole : prior ++ (middle ++ after) = chainWord tape
    whole = trans (assoc (front ++ opened) core (middle ++ after))
      (trans (assoc front opened (core ++ (middle ++ after)))
        (trans (cong (\xs => front ++ (opened ++ xs)) (sym (assoc core middle after)))
          (trans (cong (\xs => front ++ (opened ++ (xs ++ after)))
            (trans (sym (chainWordAppend (memberCore attachment) (memberBundle attachment)))
              (cong chainWord (memberSplit attachment)))) (blockWordSplit block))))

    0 appLength : (xs, ys : List Act) -> length (xs ++ ys) = length xs + length ys
    appLength [] ys = Refl
    appLength (_ :: xs) ys = cong S (appLength xs ys)

    0 offsetSum : (i, j : Nat) -> (i + 1) + j = i + S j
    offsetSum Z j = Refl
    offsetSum (S i) j = cong S (offsetSum i j)

    0 offsetLength : length prior = bundleOffset attachment
    offsetLength = trans (appLength (front ++ opened) core)
      (trans (cong (\n => n + length core) (trans (appLength front opened)
          (cong (\n => n + 1) (chainWordCount (traceBeforeBlock block)))))
        (trans (cong (\n => (transitionCount (traceBeforeBlock block) + 1) + n) (chainWordCount (memberCore attachment)))
          (trans (offsetSum (transitionCount (traceBeforeBlock block)) (transitionCount (memberCore attachment)))
            (sym (offsetExact attachment)))))

    0 posExact : at = length prior + local
    posExact = trans (memberOrdinal attachment) (cong (\n => n + local) (sym offsetLength))

    0 cancel : (baseOffset, i, j : Nat) -> (0 smaller : LT (baseOffset + i) (baseOffset + j)) -> LT i j
    cancel Z i j smaller = smaller
    cancel (S k) i j (LTESucc smaller) = cancel k i j smaller

    0 within : LT local (length middle)
    within = replace {p = LT local} (sym (chainWordCount (memberBundle attachment)))
      (cancel (bundleOffset attachment) local (transitionCount (memberBundle attachment))
        (replace {p = \x => LT x (bundleOffset attachment + transitionCount (memberBundle attachment))}
          (memberOrdinal attachment) (memberUpperBound attachment)))

    0 readNonempty : {x, y : SystemState name key value world error} -> (run : Transitions x y) ->
      (0 grammar : OrderedForcedRootBundle ne (bundleActor attachment) (memberCore attachment) [] run) ->
      (0 member : LT local (length (chainWord run))) ->
      foldl attachmentSeedStep (foldl attachmentSeedStep False prior) (take (S local) (chainWord run)) = True
    readNonempty NoTransitions grammar member = absurd member
    readNonempty (MoreTransitions edge tail) grammar member =
      bundleSeedsPrefix edge tail grammar (foldl attachmentSeedStep False prior) local
