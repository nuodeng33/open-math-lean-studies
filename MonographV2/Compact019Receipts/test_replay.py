"""Alter the contents and provenance of a completed 019 record."""
import replay as wrapper


def reject(call, *args):
    try:
        call(*args)
    except (ValueError, KeyError, TypeError, IndexError, RuntimeError, AssertionError):
        return 1
    raise AssertionError("accepted an altered 019 record")


def main():
    index = (wrapper.HERE / "Index.json").read_bytes()
    raw = (wrapper.HERE / "all.b64").read_bytes()
    args = wrapper.open_record(index, raw)
    info, r, j, plan, graph, files, packet = args
    wrapper.verify(*args)
    n = reject(wrapper.open_record, index + b" ", raw)
    n += reject(wrapper.open_record, index, raw[:-1])
    n += reject(wrapper.open_record, index, bytes([raw[0] ^ 1]) + raw[1:])

    def change(**patch):
        return reject(wrapper.verify, *args[:-1], dict(packet, **patch))

    n += change(order=packet["order"][:-1])
    n += change(phase="pilot")
    for field in ("version", "driver", "plan", "flags", "pins"):
        n += change(identity=dict(packet["identity"], **{field: None}))
    for field in ("lean", "leanchecker"):
        n += change(compiler=dict(packet["compiler"], **{field: "0" * 64}))
    for key in ("objects", "probes", "logs", "seconds", "hashes", "exit"):
        table = dict(packet[key])
        table.pop(next(iter(table)))
        n += change(**{key: table})
    last = info["endpoint"]
    row = packet["objects"][last]
    for updated in (dict(row, source="0" * 64), dict(row, imports={}), dict(row, artifacts={})):
        n += change(objects=dict(packet["objects"], **{last: updated}))
    for target in ("Stock", "Kernel0000", "Kernel0145", "Audit0000", "Audit0064", last + ".strict"):
        n += change(exit=dict(packet["exit"], **{target: 1}))
        logs = dict(packet["logs"], **{target: ""})
        hashes = dict(packet["hashes"], **{target: r.digest(b"")})
        n += change(logs=logs, hashes=hashes)
    n += change(seconds=dict(packet["seconds"], Stock=-1))
    n += change(probes=dict(packet["probes"], Audit0000="0" * 64))
    print("Checked the full 019 transcript and rejected", n, "mutations")


if __name__ == "__main__":
    main()
