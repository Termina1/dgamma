# R280 receipt index

Root: `/Users/vyacheslavshebanov/Work/dgamma-raw/r280/`. Paths below are relative to that root. Source base `f185e962c8d1ec9c6f9b18699f21773275aaaf22`; source HEAD `47a886f92b0320e9242554b99bb90b2b130cc3b5`.

## Guarded proof binds (10) and incremental validation (10/10)

Each successful native had exit 0, a sole own `Building`, no Error, and fresh TTC. The source and TTC SHA pairs match between each guarded proof and its corresponding validation receipt. Proof and D were serial with guard/48. The maximum measured process-tree peaks were 4,570,824,704 B (proof) and 4,482,826,240 B (D); the longest proof and D were 89.546428 s and 88.866555 s respectively. No inherited recredit, V refresh, dependency rebuild, or FULL. `FINAL-PLAN.txt` contains exactly the ten new modules (no older reverse dependencies in this closure); `FINAL-GROUPS.md` records dispatch.

| Bind | Proof receipt path and SHA-256 | D receipt SHA-256 under `FINAL-D/<module>/receipt.json` |
|---|---|---|
| `df2d8e747c` | `A01-1/R280SelectOriginalColumns/receipt.json` `bb7f5754a2474c5651a94512117d9377e86a05e0c6c18ea97bbe93afabbdcbc9` | `cea7d8551a0b5e5dde7179d5d4cb79b8a1970b9f156a2cb8983edad158c0dfca` |
| `2c05c20574` | `A02-1/R280OriginalOwnedOperation/receipt.json` `8bf37cab359e00c017d0a53a162d0a3482bbabbde914f4c5da523e1bd9ce5f40` | `1b4505d70b63204585cc2b0a8621949c6ed0c2bf96e3338b02bec5c08753761c` |
| `9f87acafdd` | `B01-2/R280SelectOwnedReadbacks/receipt.json` `8b00b895bc1e7ccd6ce92cb4281f40e81eccaa0db8a593a64d7e6896032727b1` | `c3aa7533418a10495834ace0a6603c9216227169b6115e79369af1eacf423126` |
| `90b865d2dc` | `C01-2/R280OriginalRightCell/receipt.json` `375d482609d0fd4fe2d5f1fc9eec58ac5195ed4e7886bab57006f18262fa356c` | `226ea186a646ef6740a65c9af1acfa6de8b03b76c950562fa016f8d4077a029e` |
| `3dcdf642e1` | `C02-1/R280LeftNextCell/receipt.json` `95c3d376cbeb68dcdf6624c41a572348e62798d8f9fc5530c0bbd1ca159607ba` | `1c3fe47aeaccda33313c83a4e94ede4842fa4ff9db350222e3682a20d91fc22a` |
| `7bffefb714` | `C03-1/R280OriginalLeftNextCell/receipt.json` `99af7f60a9b0464f0d97c27be6b62ca54629416674c5308aea74e7826ec9e645` | `11d688a1983769d1d1f6670a07dbe2c5f21be5ca36d1fdb110b78aff4111ce48` |
| `4ad6a06112` | `C04-1/R280OriginalCellContact/receipt.json` `991a7b7b7a991fe35bf0b1500f560bd1280bcdd2c74050186cc892cb2280d7b8` | `ee127fc0be82dfaf3eb8730fb99608d30d3910302b99730cd698e268594dd808` |
| `4567bfc2ec` | `C05-1/R280MeasureOriginalContact/receipt.json` `850660d4f20cb2b2201c9d5dec17d0bdbcca38e92bbea8c48cccf0bb27d81d94` | `a8a990f78b778d153c6498bf7a02f3ec101d7b61ae28764fc75906581968cdee` |
| `27d2938d49` | `C06-2/R280ContactAdjacentTape/receipt.json` `bf3e23949505be311134e4a3d5901871df5d29787621d67550b02e10ff5819bc` | `7991f823a7a21e6ff9c05cc185124f846c8d4625df5cad4dbb2a8d337ad78ede` |
| `47a886f92b` | `C07-1/R280ReplayOriginalOACell/receipt.json` `27d00f49c40a06ee8a9fd4ff52bdccce7f413b425b4e050e590ba65df51d0e96` | `6b761868859c2b2988abc08aa953c2941d9f74ebf35455491dddbfe93903a324` |

## Rejected proof natives (3; no credit)

| Receipt | SHA-256 | Reason |
|---|---|---|
| `B01-1/R280SelectOwnedReadbacks/receipt.json` | `17fbc42e263a55923d59b37a0190c6735d91e36ec9c41d47e24b05f14bdce36a` | Exit 0 but `Error`: missing direct defining import `CP5O19ReplayObservationSpike`. |
| `C01-1/R280OriginalRightCell/receipt.json` | `099d182fc52f20141efd2cbcabfe4154221937deb43bc3f587bc1f85c9f6bac6` | Explicit edge pattern refines to the selected opening; replace only the overlapping binder in the opening branch. |
| `C06-1/R280ContactAdjacentTape/receipt.json` | `35d0d819489dcf34ebb23814b1eef899841b73000ec74095ea948374e496b75e` | Refl cannot unify the two captured state indices. Quantify the two indices in the local join helper. |

## Seeded package and gate

- Separate seeded `--package`, guard/18: exit 0, zero `Building`, quiet stdout/stderr and 207 seed pins. `FINAL-PKG/dgamma/receipt.json` `12f402eb513fc9fcebd1c897ea9e94c701896fa31459bcbb7caa4a2171097d6d`.
- `verify.py --since f185e962c8d1ec9c6f9b18699f21773275aaaf22 FINAL-PKG FINAL-D` reported `INCREMENTAL OK 10 + package/207`.
- `gate.py main f185e962c8d1ec9c6f9b18699f21773275aaaf22 --others-live` verified ownership, source tree, freeze and `[1,2,0,0,1,0]`; no compiler candidates at sample. `git diff --check` passed.

```text
65f01f24f0de9c2c8aef6da524fd2060f3ad475fb9484a3cd2fa9ecf45925a14  SOURCE-D-INVENTORY.json
659ab4f1815c318944fc0e652c9546e2380382baf001bfc8eed386cb4306110e  FINAL-PLAN.txt
bcc0b48bae4c1527760378e5ac97a6daba8bde97558748b2be2103e8d961ed67  FINAL-GROUPS.md
a0bce26e78aadca6c01b8d13bc7d15386cee39227ec6225abe8ddb45351443f5  FINAL-D/result.json
9faf2651114155f24501f89c505497ebec93e546ede7492f0522f67a20d21d56  FINAL-PKG/result.json
caba219135328c9c8e6dd59a564be0525d6bd27a53e9268d512d03cd34aa502a  FINAL-VERIFY.log
90e11990157ed5b0124d6d3a436cba988acd13f8b4679e5f12bba513df247363  FINAL-GIT-GATE.log
78999d8aa4f4f5a2866bca19dfca67ef88b0f51b0444cf269465b549d756fe66  NEXT-GENERAL.md
```
