# Chapter 5 §5.8 · Rolling preparation with prescribed source counts

The candidate `rolling_from_one_example` needs only one example of eligible, disjoint sources in nested pivot sets of the permitted sizes. The source values can differ from those selected during execution. The intermediate theorem `rolling_with_quotas` states the original five conclusions for one actual adaptive preparation, with the number of distinct source pivots in each set prescribed in advance. The identities of those pivots can be chosen at the actual prefix. The hypothesis `QuotaPlan` lists the lower and upper source sizes, cumulative room below the Dth largest pivot at each preparation, and the terminal size of at least n/2. The schedule, chronology, initial reached state and large-scale hypotheses are explicit. The proof tracks counts while advancing the actual preparation trace. No hypothesis quantifies over source policies on all future histories.

These are verification inputs. The handoff adds no claim that these new endpoints have passed Lean. The original unconditional second-term theorem and the earlier Rolling argument are independent of this proposed strengthening.

## Files and inputs

Use Python 3.10 or later. Preserve all bytes. The five execution files are `jobs.py`, `plan.json`, `rolling.zip`, `AvailableQuotas.lean` and `QuotaRolling.lean`. The ZIP contains nineteen previously verified Rolling sources, including RestrictedEnd and RestrictedFirstNext, together with SourceCapacity. The two visible source files provide the one-based count selection and the application to the entire original trace. The first and next step proofs refine the witness-producing constructions in RestrictedFirstNext.

The previous `limits` job must have completed successfully on this host. Retain its source files, objects, companion files, original strict logs, replay logs and `limits.json`. Use the SHA-256 of that file from the previously verified limits run. The driver checks this identity and all 626 shared source, object, companion and direct-import records before and after compiling. It writes only to a different output directory. No earlier Lean object is recreated by this job.

```sh
python3 -B jobs.py
python3 -B jobs.py --mathlib
python3 -B jobs.py --extract /new/inspection-tree
```

The optional argument `--archives /path/to/Chapter05` compares the old sources with the Rolling and SourceCapacity archives. The direct Mathlib imports are Mathlib.Algebra.BigOperators.Group.Finset.Basic, Mathlib.Data.Finset.Card and Mathlib.Order.Interval.Finset.Nat. Their transitive dependencies are normally already present in the limits build.

## Run on Linux

Use the same Lean 4.37.1 installation and nine clean Lake packages as the verified limits job.

```sh
python3 -B -u jobs.py --bin /lean/bin --packages /project/.lake/packages \
  --limits-dir /work/transfer --pin LIMITS_RECEIPT_SHA256 --output /work/quota
```

Use a new output directory for the first run. Add `--resume` to continue from the saved checkpoint, with unchanged inputs. The driver examines all 22 extra modules using the strict options, independent `leanchecker -v` calls and individual `collectAxioms` and `#print axioms` checks. It also requires six specific theorem names. All calls run sequentially. Failure at any stage rules out a complete receipt.

## Verify returned logs

The final summary identifies the new receipt and packet by SHA-256 and gives the number of fragments. Read consecutive fragments starting with zero, up to one below the count, then concatenate them. Each contains at most 11,200 base64 characters.

```sh
python3 -B jobs.py --output /work/quota --chunk 0
python3 -B jobs.py --limits-json /checked/limits/verified.json --pin LIMITS_RECEIPT_SHA256 \
  --verify quota.b64 --receipt QUOTA_RECEIPT_SHA256 --packet QUOTA_PACKET_SHA256 \
  --save /new/checked-quota
```

The receiving check needs the already authenticated full limits receipt from the preceding job. It binds the new receipt to that exact prior object graph and inspects all 45 returned logs, including the declaration table. Binary objects remain on the build host.
