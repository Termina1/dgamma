module DGamma.L2R109ReplayOriginalGrammar

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R75NativeRequests
import DGamma.L2R76PairedExternalAtSnapshot
import DGamma.L2R109OriginalSuffixGrammar
import DGamma.L2R109ReplayGrammarHead
import DGamma.L2R109ReplayedSuffix
import DGamma.L2R109SuffixRequest

%default total
%unbound_implicits off

||| Interpret the positive original grammar. Each call consumes the
||| preceding actual reached target and uses this original edge's decisions.
export
replayOriginalGrammar : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} ->
  {0 old : Transitions a z} -> OriginalSuffixGrammar old ->
  (current : SystemState name key value world error) ->
  (0 same : runtimeSnapshot a = runtimeSnapshot current) ->
  (0 valid : (ne : DecEq name) -> (ke : DecEq key) -> registryWellFormed @{ne} @{ke} current = True) ->
  ReplayedSuffix old current
replayOriginalGrammar GrammarEnd current same valid =
  MkReplayedSuffix current NoTransitions (DGamma.CP3.AvailabilityEnd current) same valid Refl Refl (\_ => SameExternalOrchestrationEnd)
replayOriginalGrammar {a} (GrammarStep (Fired {afterState = b} ne ke action tag original) {tail} role remaining)
    current same valid =
  case replayGrammarHead ne ke role original current same (valid ne ke) of
    Element next auth =>
      case replayOriginalGrammar remaining next (fst (snd auth)) (snd (snd auth)) of
        MkReplayedSuffix final reached available snapshot finalValid word count external =>
          MkReplayedSuffix final (MoreTransitions
            (Fired {before = current} {afterState = next} ne ke action tag (fst auth)) reached)
            (DGamma.CP3.AvailabilityStep current
              (Fired {before = current} {afterState = next} ne ke action tag (fst auth)) reached available)
            snapshot finalValid (cong ((action, tag) ::) word) (cong S count)
            (\observe => pairedExternalAtSnapshot observe
              (Fired {before = a} {afterState = b} ne ke action tag original)
              (Fired {before = current} {afterState = next} ne ke action tag (fst auth))
              tail reached Refl same (external observe))
