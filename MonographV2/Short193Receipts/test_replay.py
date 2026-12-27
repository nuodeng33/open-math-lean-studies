"""Mutate both the outer pin and individual records inside the receipt."""
import replay as r


def reject(call, *args):
    try:
        call(*args)
    except (ValueError, KeyError, TypeError):
        return 1
    raise AssertionError("an altered proof record was accepted")


def main():
    index = (r.HERE / "Index.json").read_bytes()
    raw = (r.HERE / "Receipt.b64").read_bytes()
    args = r.read(index, raw)
    r.verify(*args)
    total = reject(r.read, index + b" ", raw)
    total += reject(r.read, index, raw[:-1])
    total += reject(r.read, index, bytes([raw[0] ^ 1]) + raw[1:])
    header, contents = args[:-1], args[-1]

    def changed(**changes):
        return reject(r.verify, *header, dict(contents, **changes))

    for field in ["order", "goals"]:
        total += changed(**{field: contents[field][:-1]})
    for field in ["driver", "plan", "pins", "lean", "flags", "case"]:
        total += changed(identity=dict(contents["identity"], **{field: None}))
    objects = contents["objects"]
    last = contents["order"][-1]
    for field in ["src", "obj", "src_after", "obj_after", "companions", "companions_after", "imports"]:
        total += changed(objects=dict(objects, **{last: dict(objects[last], **{field: None})}))
    for field in ["hashes", "logs", "exit", "table", "axioms", "probes", "seconds"]:
        total += changed(**{field: {}})
    for label in ["Kernel0000.log", "Kernel0024.log", "Audit0000.log", last + ".strict.log"]:
        logs = dict(contents["logs"])
        logs[label] = "unexpected output"
        hashes = dict(contents["hashes"])
        hashes[label] = r.sha256(logs[label].encode()).hexdigest()
        total += changed(logs=logs, hashes=hashes)
    if total != 29:
        raise AssertionError(total)
    print("Rejected", total, "altered copies of the system 193 evidence.")


if __name__ == "__main__":
    main()
