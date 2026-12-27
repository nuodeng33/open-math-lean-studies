"""Reject substitutions in the source inventory, kernel logs and generated equation lists."""
from copy import deepcopy
import replay as r


def reject(call, *args):
    try:
        call(*args)
    except (ValueError, KeyError, TypeError, StopIteration, IndexError):
        return 1
    raise AssertionError("invalid 185 record accepted")


def main():
    saved, m, packet = r.load()
    r.verify(saved, m, packet, False)
    raw = [r.source(r.HERE / "Index.json"), (r.HERE / "Sources.json").read_bytes(),
           (r.HERE / "Receipt.b64").read_bytes()]
    count = 0
    for i in range(3):
        altered = list(raw)
        altered[i] += b" "
        count += reject(r.open_record, *altered)
    c = r.checker
    for n in m["order"]:
        p = dict(packet, objects=dict(packet["objects"]))
        p["objects"][n] = dict(p["objects"][n], src_after="0"*64)
        count += reject(c.verify, m, p)
    table = {}
    for label, names, buf, goals in c.audits(m["order"]):
        entries, _ = c.read_audit(packet["logs"][label+".log"], names, goals)
        table.update(entries)
    for t in range(5):
        for column in range(5):
            owner = c.full(f"OcticDirectT{t}C{column}Consume")
            for kind in ("Data", "Val"):
                key = c.PREFIX + f"qDT{t}W{kind}.eq_1"
                alt = dict(table)
                alt[owner] = dict(alt[owner])
                item = alt[owner].pop(key)
                count += reject(c.named_theorems, alt)
                alt[owner][key] = dict(item, axioms=[])
                count += reject(c.named_theorems, alt)
                alt[owner][key] = dict(item, theorem=False)
                count += reject(c.named_theorems, alt)
    extra = deepcopy(table)
    owner = c.full("OcticDirectT0C0Consume")
    name = c.PREFIX + "qDT0C0_relation"
    extra[c.full("OcticDirectT0C1Consume")][name] = table[owner][name]
    count += reject(c.named_theorems, extra)
    for label in packet["logs"]:
        if label.startswith(("Kernel", "Audit")):
            p = dict(packet, logs=dict(packet["logs"]), sha256=dict(packet["sha256"]))
            p["logs"][label] = "\n".join(packet["logs"][label].splitlines()[1:])
            p["sha256"][label] = r.sha(p["logs"][label].encode())
            count += reject(c.verify, m, p)
    for field in ("lean", "flags", "programs", "manifest"):
        p = dict(packet, identity=dict(packet["identity"]))
        p["identity"][field] = "4.37.0"
        count += reject(c.verify, m, p)
    for n in ("exit", "counts", "probes", "claims", "objects"):
        count += reject(c.verify, m, dict(packet, **{n: {}}))
    r.verify(saved, m, packet, False)
    print("Rejected", count, "altered records for 185")


if __name__ == "__main__":
    main()
