# Independent replays of partitioned Chapter 3 certificates

The [partition driver](../SplitJobs/README.md) reconstructs each proof from the pinned original inputs. It preserves all declarations and partitions only between complete definition and lemma pairs. Each packet includes every strict transcript, the output of all declaration audits and the exact kernel coverage of each batch.

Run from the root with Python 3.11 or later. Use a new destination for optional extraction.

~~~sh
python3 -B MonographV2/SplitReceipts/replay.py
python3 -B MonographV2/SplitReceipts/replay.py --extract "$OUT"
~~~

| Case | Original modules | Checked modules | Declarations | Required claims |
| --- | ---: | ---: | ---: | ---: |
| [028](Evidence/028.b64) | 58 | 141 | 36623 | 1 |
| [177](Evidence/177.b64) | 39 | 84 | 18999 | 5 |
| [238](Evidence/238.b64) | 37 | 84 | 24374 | 1 |
| [252](Evidence/252.b64) | 67 | 203 | 44928 | 1 |
