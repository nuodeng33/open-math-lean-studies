# Chapter 5 §5.11 · Segmented construction and real limits

The [returned evidence](../RemoteEvidence/README.md) verifies the construction and both its analytic and asymptotic consequences. The links below open the exact Lean sources of the four final modules.

- [Wiring and the eventual 0.612 guarantee](Endpoints/Endpoint.lean)
- [Analytic parameter selection and comparison of the three models](Endpoints/AnalyticWiring.lean)
- [Normalized lower limit for the unrestricted real degree](Endpoints/RealLimit.lean)
- [The lower bound 613/1000 for all three models](Endpoints/AllLimits.lean)

Run `python3 -B check_endpoints.py` in this directory to compare those files byte for byte with the two source archives and check all nine names against the limits receipt.

## Scope

| Case | Sources | Audited construction modules | Main claims |
| --- | ---: | ---: | --- |
| `wiring` | 226 | 124 | The eight rank templates give actual circuits. Each sufficiently large budget achieves the proposed length and the 0.612 threshold. The controlling parameters and readout can be chosen analytically. |
| `limits` | 756 | 126 | With the second-term converse, the normalized lower limit is at least 613/1000 in all three models, in particular strictly above 61/100. |
| `row0` through `row7` | 104–110 | 15–21 | One specified template certificate. |

The construction uses its own witnesses. The first-edition seed-1234 determinants have a separate verification under PrintedJ. The core proof and converse draw on the released JointRank, PrintedShort and Rolling closures. The source archive identifies the 42-input handoff by its digest in the plan. In the split certificates the original matrix and witness data remain unchanged. Some neighboring block proofs share a file, with separate names for their private lemmas. Row 7 retains its original decomposition. The verifier recovers the original long hexadecimal tokens before comparing their values to the actual Lean fields.

## Files

Use Python 3.10 or later. Keep the original LF bytes of the driver and plan. Each ZIP contains UTF-8 Lean source files only. For `wiring` and the row jobs download `jobs.py`, `plan.json` and `wiring.zip`. For `limits` also download `limits.zip`. The lists of direct Mathlib imports are provided as separate text files. The driver does not fetch dependencies.

```sh
python3 -B jobs.py --case wiring
python3 -B jobs.py --case wiring --mathlib
python3 -B jobs.py --case limits --extract /new/sources
```

The first command validates the input hashes and direct import graph. The extraction option writes a fresh source tree with its inspection program. None of these commands runs Lean.

## Linux build

Use the pinned Lean 4.37.1 Linux binaries and the nine clean Git checkouts with built caches in a Lake packages directory. The first command creates a new output directory. The second extends the same state to the complete limits claim. The same mechanism allows a single-row run before the full construction. After any interruption add `--resume` to continue the same case. The driver checks every existing source, artifact digest, direct import digest and raw log before reusing it.

```sh
python3 -B jobs.py --case wiring --bin /lean/bin --packages /project/.lake/packages --output /work/transfer
python3 -B jobs.py --case limits --bin /lean/bin --packages /project/.lake/packages --output /work/transfer --resume
```

If the same host still has a successful PrintedJ R1 or R6 directory with intact objects, add `--reuse /work/printed1 --pin RECEIPT_SHA256` to the first build. Use the previously verified SHA-256 of its original `verified.json`. This copies up to 94 source-identical dependencies and their original strict logs after checking all direct dependencies and companion artifact digests. A transported log packet alone is insufficient for this option.

The 74 original MatrixCertificates modules in the first case, and the further MatrixCertificates modules required for the converse, use the original `-j1 --trust=0` options. All other modules also use `-DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`. The driver rejects warning and error diagnostics. It invokes a single Lean or checker process at a time.

Both cases have 102 or more historical dependencies. The construction has at most 134 exact historical records including its previously certified pieces. The limits case has at most 662. A previous replay is eligible only when the source digest, current main object digest and digest of every direct local import object match the pinned earlier record. All remaining modules run the standard `leanchecker -v` individually. Both final entry modules require fresh replay. Add `--full` to require a fresh executable replay for every module in the selected closure. All construction declarations receive both `collectAxioms` and `#print axioms` checks. The three permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Evidence

The last line reports the receipt digest, packet digest and number of chunks. The driver writes `wiring.json` and `wiring.b64`, or the corresponding case name. Each packet records all raw UTF-8 logs. The witness suffix is losslessly regenerated from the pinned original hexadecimal tokens. The builder and receiver each compare all 448 values for the full construction. The digest of the complete original inspection log covers every byte, including that suffix.

```sh
python3 -B jobs.py --case wiring --output /work/transfer --chunk 0
python3 -B jobs.py --case wiring --verify wiring.b64 --packet PACKET_SHA256 --receipt RECEIPT_SHA256 --save /new/checked
```

Read consecutive chunk numbers starting at zero and ending one below the returned count. Chunks contain at most 11,200 base64 characters each. Concatenate them in order. The receiver accepts line breaks between chunks and restores all original logs with `--save`. Add `--archives /path/to/Chapter05` to compare the historical references against the original published manifests, sources and object identities. This path must contain the referenced JointRank, PrintedShort or Rolling directories. The optional archive comparison also works with the source-only command. Use `--full` during verification if the run was required to produce fresh replays for the entire closure.
