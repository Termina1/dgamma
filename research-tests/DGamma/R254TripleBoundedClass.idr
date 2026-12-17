module DGamma.R254TripleBoundedClass

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R249LocatePhysicalRead
import DGamma.R250NativeCuts
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R254ReadWithinBlock
import DGamma.R254SourceEdgeInBlock
import DGamma.R254TripleBlockOccurrenceClass
import Data.Nat

%default total
%unbound_implicits off

||| Consumer shape for the R253 word fold: the same physically located
||| classification at any proved in-bounds original block read.
public export
0 r254TripleBoundedClass :
  {actor : Nat} ->
  (block : LocatedOpenEpisodeBlock Nat R45Key Unit String R45Value r45NameEq r45KeyEq actor r252TripleTape) ->
  (position : Nat) -> LT position (actorBlockTransitionCount block) ->
  (label : Action Nat R45Key R45Value Unit String) ->
  rawClosingActionAt Nat R45Key Unit String R45Value (transitionCount (traceBeforeBlock block) + position) r252TripleTape = Just label ->
  Either (isLifecycleAction label = True, actionOwner label = actor)
    (label = OInsert 3 (ChildOf 0) r45Child, actor = 0, transitionCount (traceBeforeBlock block) + position = 4)
r254TripleBoundedClass block position bound label read =
  case r249LocatePhysicalRead r252TripleTape (transitionCount (traceBeforeBlock block) + position) label read of
    (origin ** absolute) =>
      case r249LocatePhysicalRead (actorBlockTrace block) position label
             (trans (sym (r254ReadWithinBlock block position bound)) read) of
        (local ** relative) =>
          case r254TripleBlockOccurrenceClass block origin
                 (r254SourceEdgeInBlock block origin position (MkO19OccurrenceAt label local relative) absolute) of
            Left lifecycle => Left lifecycle
            Right (inserted, parent, index) => Right (inserted, parent, trans (sym absolute) index)
