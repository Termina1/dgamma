module DGamma.CP5L3R11CanonicalPresentOrigin

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R11CanonicalBirthParentSupported
import DGamma.CP5L3R11ScanNativeGenerations
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Every present canonical entry comes from a real original root Insert, or
||| from a canonical generated Insert with an originally supported parent.
||| The native current scan authenticates the birth; no original uniqueness
||| or premise about the final canonical registry's domain is needed.
public export
0 l3r11CanonicalPresentOrigin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  {original : Transitions initial finalState} ->
  (capital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq original) ->
  (selected : name) -> (fiber : Fiber name key value world error) ->
  (0 found : lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected
    (registry (canonicalFinal (canonicalSchedule capital))) = Just fiber) ->
  Either
    (component : Component key value world error ** LocatedActionOccurrence (OInsert selected Root component) original)
    (parent : name ** component : Component key value world error **
      (LocatedGeneratedRegistration selected parent component (canonicalTrace (canonicalSchedule capital)),
       isSupported {name} {key} {value} {world} {error} @{nameEq} @{keyEq} parent finalState = True))
l3r11CanonicalPresentOrigin {name} {key} {world} {error} {value} nameEq keyEq protocol capital selected fiber found =
  case l3r11ScanNativeGenerations nameEq 0 [] (canonicalTrace (canonicalSchedule capital)) of
    (last ** (live ** scanned)) =>
      case currentDomainFromEmptyScan name key world error value nameEq keyEq
        (canonicalTrace (canonicalSchedule capital)) last live scanned
        (replayAligned (canonicalReplayPremises capital)) (replayInitialEmpty (canonicalReplayPremises capital))
        selected fiber found of
        (stamp ** current) => case currentBirthFromGenerationScan name key world error value nameEq
          (canonicalTrace (canonicalSchedule capital)) last live scanned selected stamp current of
          MkCurrentGenerationBirth Root component birth _ =>
            Left (component ** replayActionOrigin (canonicalOccurrenceCorrespondence capital) birth)
          MkCurrentGenerationBirth (ChildOf parent) component
            (MkLocatedActionOccurrence before afterState earlier step later exact split) _ =>
              Right (parent ** component **
                ( MkLocatedGeneratedRegistration before afterState earlier step later exact split,
                  l3r11CanonicalBirthParentSupported nameEq keyEq protocol capital
                    (MkLocatedGeneratedRegistration before afterState earlier step later exact split)))
