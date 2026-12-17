module DGamma.L2R109WholeCatalogSections

import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R72PhysicalCut
import DGamma.L2R72ResearchTrail
import DGamma.L2R75NativeRequests
import DGamma.L2R108OldRequestWord
import DGamma.L2R108ReachedCore
import DGamma.L2R109ReplayedSuffix
import DGamma.L2R109WholeRelocation
import DGamma.L2R109CatalogRequests
import DGamma.L2R109OriginalWholeRequests
import DGamma.L2R109ReachedWholeRequests
import DGamma.L2R109RequestLength
import DGamma.L2R109CatalogOnTrail
import DGamma.L2R109CatalogAppend

%default total
%unbound_implicits off

||| The unchanged catalog prefix and suffix have the same rows and
||| ordinals on both actual tapes. The selected Root changes address only.
export
0 wholeCatalogSections : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  {owner, child, root : name} -> {moving : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) tape) -> {0 k : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) k) ->
  {0 prior : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth)} ->
  (run : WholeRelocation owner child root moving birth cut prior) ->
  (oldTrail : DGamma.CP3.AvailabilityTrace name key world error value tape) ->
  (scanRootCatalog 0 (researchTrail oldTrail) = catalogRequests 0 (nativeRequests (cutPrefix cut)) ++ MkRootCatalogEntry (k + 5) root moving :: catalogRequests (k + 6) (nativeRequests (afterActionOccurrence birth)),
   scanRootCatalog 0 (researchTrail (wholeAvailability run)) = catalogRequests 0 (nativeRequests (cutPrefix cut)) ++ MkRootCatalogEntry k root moving :: catalogRequests (k + 6) (nativeRequests (afterActionOccurrence birth)))
wholeCatalogSections {name} {key} {world} {error} {value} {owner} {child} {root} {moving} birth {k} cut run oldTrail =
  case originalWholeRequests birth cut run of
    (comp ** oldWord) =>
      (trans (catalogOnTrail oldTrail 0) (trans (cong (catalogRequests 0) oldWord) (finishOld comp)),
       trans (catalogOnTrail (wholeAvailability run) 0) (trans (cong (catalogRequests 0) (reachedWholeRequests birth cut run)) finishNew))
  where
    0 frontWord : List (Action name key value world error, RuleTag)
    frontWord = nativeRequests (cutPrefix cut)

    0 tailWord : List (Action name key value world error, RuleTag)
    tailWord = nativeRequests (afterActionOccurrence birth)

    0 count : length frontWord = k
    count = trans (requestLength (cutPrefix cut)) (cutCount cut)

    0 finishOld : (comp : Component key value world error) ->
      catalogRequests 0 (frontWord ++ (oldRequestWord owner child comp ++ (OInsert root Root moving, transitionTag (locatedTransition birth)) :: tailWord)) =
      catalogRequests 0 frontWord ++ MkRootCatalogEntry (k + 5) root moving :: catalogRequests (k + 6) tailWord
    finishOld comp = trans (catalogAppend 0 frontWord (oldRequestWord owner child comp ++ (OInsert root Root moving, transitionTag (locatedTransition birth)) :: tailWord))
      (trans (cong (\n => catalogRequests 0 frontWord ++ catalogRequests n
          (oldRequestWord owner child comp ++ (OInsert root Root moving, transitionTag (locatedTransition birth)) :: tailWord)) count)
        (cong2 (\birthAt, suffixAt => catalogRequests 0 frontWord ++ MkRootCatalogEntry birthAt root moving :: catalogRequests suffixAt tailWord)
          (plusCommutative 5 k) (plusCommutative 6 k)))

    0 finishNew : catalogRequests 0 (frontWord ++ ((OInsert root Root moving, OInsertTag) ::
      oldRequestWord owner child (selectedChild (movedCore run)) ++ tailWord)) =
      catalogRequests 0 frontWord ++ MkRootCatalogEntry k root moving :: catalogRequests (k + 6) tailWord
    finishNew = trans (catalogAppend 0 frontWord ((OInsert root Root moving, OInsertTag) ::
        oldRequestWord owner child (selectedChild (movedCore run)) ++ tailWord))
      (trans (cong (\n => catalogRequests 0 frontWord ++ catalogRequests n ((OInsert root Root moving, OInsertTag) ::
          oldRequestWord owner child (selectedChild (movedCore run)) ++ tailWord)) count)
        (cong (\suffixAt => catalogRequests 0 frontWord ++ MkRootCatalogEntry k root moving :: catalogRequests suffixAt tailWord) (plusCommutative 6 k)))
