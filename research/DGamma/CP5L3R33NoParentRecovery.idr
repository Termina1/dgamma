module DGamma.CP5L3R33NoParentRecovery

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R14RecoveryActor
import DGamma.CP5L3R14RecoveryActorSound
import DGamma.CP5L3R33RecoveryWord
import Data.List.Elem

%default total
%unbound_implicits off

||| Reflect exclusion in the real outcome-sensitive roster, counting all
||| four production forms of entering parent recovery.
public export
0 l3r33NoParentRecovery : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} ->
  (parent : name) -> (tape : Transitions first end) ->
  Not (Elem (Just parent) (l3r33RecoveryWord tape)) -> NoParentRecovery parent tape
l3r33NoParentRecovery _ NoTransitions _ = NoParentRecoveryEnd
l3r33NoParentRecovery parent (MoreTransitions step@(Fired _ _ action tag _) rest) denied =
  NoParentRecoveryStep step rest
    (\rec => denied (replace {p = \actor => Elem actor (l3r33RecoveryWord (MoreTransitions step rest))}
      (l3r14RecoveryActorSound step rec) Here))
    (l3r33NoParentRecovery parent rest (\member => denied (There member)))
