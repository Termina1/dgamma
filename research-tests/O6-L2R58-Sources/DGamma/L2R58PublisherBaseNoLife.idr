module DGamma.L2R58PublisherBaseNoLife

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R44CanonicalRun
import DGamma.L2R47Order
import DGamma.L2R48BoundWindows
import DGamma.L2R53NativePublisher
import DGamma.L2R53ReadySource
import DGamma.L2R54PublicationTape
import DGamma.L2R56PublisherWindows

import DGamma.L2R35LeafSuffix
import DGamma.L2R39ExtendedWindow
import Data.Fin
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Decidable
import DGamma.L2R16AnchorStates
import DGamma.L2R34Native
import DGamma.L2R39ParentStem
import DGamma.L2R42Normalize
import DGamma.L2R44SourceChoice
import DGamma.L2R45Source
import DGamma.L2R53Publisher
import DGamma.L2R56PublisherSingleton

%default total
%unbound_implicits off

||| Both publishers are excluded from lifecycle in the actual old base.
||| For Root4, restrict the no-earlier certificate at its checked earlier opening
||| past the whole Root5 life; no state or nominal window equality is used.
export
0 publisherBaseNoLife :
  {0 actual : CanonicalReleaseReturn publishingReadySource} ->
  {0 firstLife : PublishedRootLife 5 False (canonicalDestination publishingReadySource actual)} ->
  {0 secondLife : PublishedRootLife 4 True (pubEnd firstLife)} ->
  (located : AdjacentPublisherWindows (canonicalWhole publishingReadySource actual) firstLife secondLife) ->
  (NoLifecycleBy 5 (canonicalWhole publishingReadySource actual),
   NoLifecycleBy 4 (canonicalWhole publishingReadySource actual))
publisherBaseNoLife {actual} {firstLife} located =
  (replace {p = clearAt 5} (readsNativeStart (fiveWindow located))
      (noEarlierLifecycle (placedWindow (fiveWindow located))),
   prefixClear (canonicalWhole publishingReadySource actual) (rootFivePublicationTape firstLife)
     (replace {p = clearAt 4} (readsNativeStart (fourWindow located))
       (noEarlierLifecycle (placedWindow (fourWindow located)))))
  where
    0 clearAt : (who : Nat) -> (cut : SystemState Nat Bool (\_ => Unit) Unit String ** Transitions (siblingState 0) cut) -> Type
    clearAt who (_ ** steps) = NoLifecycleBy who steps

    0 prefixClear : {0 start, middle, finish : SystemState Nat Bool (\_ => Unit) Unit String} ->
      {0 who : Nat} -> (before : Transitions start middle) -> (suffix : Transitions middle finish) ->
      NoLifecycleBy who (appendTransitions before suffix) -> NoLifecycleBy who before
    prefixClear NoTransitions suffix absent = NoLifecycleByEnd
    prefixClear (MoreTransitions head rest) suffix (NoLifecycleByStep _ _ skipOwner later) =
      NoLifecycleByStep head rest skipOwner (prefixClear rest suffix later)
