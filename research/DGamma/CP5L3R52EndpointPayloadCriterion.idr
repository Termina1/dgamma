module DGamma.CP5L3R52EndpointPayloadCriterion

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R52CapabilityEntry
import DGamma.CP5L3R52MappedProviderReads
import DGamma.CP5L3R52RequiredProviderPayloads
import DGamma.CP5L3R52ResolveEntryReadback
import DGamma.CP5L3R52ResolveSuccessfulEntries
import DGamma.CP5L3R52ViewProviderAt
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Successful endpoint-vector agreement is equivalent to agreement of
||| just the corresponding successful payloads needed by this consumer.
public export
0 l3r52EndpointPayloadCriterion :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (raw : NameBijection name) -> (deps : List key) ->
  (left, right : SystemState name key value world error) -> (viewL, viewR : View name deps) ->
  ((wanted : key) -> (index : Elem wanted deps) -> L3R52MappedProviderReads nameEq keyEq raw left right wanted
    (l3r52ViewProviderAt viewL index) (l3r52ViewProviderAt viewR index)) ->
  (capability : DepValues key value deps) ->
  resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
    deps viewL (registry left) = Just capability ->
  ( (resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error} deps viewL (registry left) =
      resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error} deps viewR (registry right) ->
      L3R52RequiredProviderPayloads nameEq keyEq raw left right deps),
    (L3R52RequiredProviderPayloads nameEq keyEq raw left right deps ->
      resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error} deps viewL (registry left) =
      resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error} deps viewR (registry right)) )
l3r52EndpointPayloadCriterion {name} {key} {world} {error} {value} nameEq keyEq raw deps left right viewL viewR observations capability leftRead =
  (necessary, sufficient)
  where
    0 compareHit : (state : SystemState name key value world error) -> (wanted : key) ->
      {nameL, nameR : name} -> (same : nameL = nameR) -> {providedL, providedR : value wanted} ->
      providerValueAt @{nameEq} @{keyEq} nameL wanted state = Just providedL ->
      providerValueAt @{nameEq} @{keyEq} nameR wanted state = Just providedR -> providedL = providedR
    compareHit state wanted same hitA hitB = justInjective
      (trans (sym hitA) (trans (cong (\provider => providerValueAt @{nameEq} @{keyEq} provider wanted state) same) hitB))

    0 necessary : (resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error} deps viewL (registry left) =
      resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error} deps viewR (registry right)) ->
      L3R52RequiredProviderPayloads nameEq keyEq raw left right deps
    necessary same wanted index selected scan providedL providedR hitL hitR =
      use (observations wanted index) (justInjective (trans (sym scan) (leftProviderScan (observations wanted index))))
      where
        0 use : (reads : L3R52MappedProviderReads nameEq keyEq raw left right wanted
          (l3r52ViewProviderAt viewL index) (l3r52ViewProviderAt viewR index)) ->
          selected = l3r52ViewProviderAt viewL index -> providedL = providedR
        use reads sameLeft = trans
          (compareHit left wanted sameLeft hitL (l3r52ResolveEntryReadback nameEq keyEq deps left viewL capability leftRead wanted index))
          (sym (compareHit right wanted (trans (cong (renameForward raw) sameLeft) (mappedProvider reads)) hitR
            (l3r52ResolveEntryReadback nameEq keyEq deps right viewR capability (trans (sym same) leftRead) wanted index)))

    0 sufficient : L3R52RequiredProviderPayloads nameEq keyEq raw left right deps ->
      resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error} deps viewL (registry left) =
      resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error} deps viewR (registry right)
    sufficient residual = case l3r52ResolveSuccessfulEntries nameEq keyEq deps left right viewL viewR (\wanted, index =>
      use wanted index (observations wanted index)) of
        (_ ** (hitL, hitR)) => trans hitL (sym hitR)
      where
        0 use : (wanted : key) -> (index : Elem wanted deps) ->
          L3R52MappedProviderReads nameEq keyEq raw left right wanted (l3r52ViewProviderAt viewL index) (l3r52ViewProviderAt viewR index) ->
          (provided : value wanted **
            ( providerValueAt @{nameEq} @{keyEq} (l3r52ViewProviderAt viewL index) wanted left = Just provided,
              providerValueAt @{nameEq} @{keyEq} (l3r52ViewProviderAt viewR index) wanted right = Just provided ))
        use wanted index reads = (leftProviderValue reads **
          ( stableValuePresent (leftProviderSnapshot reads),
            trans (stableValuePresent (rightProviderSnapshot reads)) (cong Just (sym
              (residual wanted index (l3r52ViewProviderAt viewL index) (leftProviderScan reads)
                (leftProviderValue reads) (rightProviderValue reads) (stableValuePresent (leftProviderSnapshot reads))
                (trans (cong (\provider => providerValueAt @{nameEq} @{keyEq} provider wanted right) (mappedProvider reads))
                  (stableValuePresent (rightProviderSnapshot reads)))))) ))
