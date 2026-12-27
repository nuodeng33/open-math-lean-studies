"""Exercise archived evidence checks and the underlying mutation suite."""
import subprocess
import sys
import replay as r


def reject(f, *args):
    try:
        f(*args)
    except (ValueError, TypeError, KeyError, IndexError):
        return 1
    raise AssertionError("accepted altered evidence")


def main():
    index = (r.HERE / "Index.json").read_bytes()
    path = r.HERE / "Receipt.b64"
    data = path.read_bytes()
    info, packet = r.read(index, data)
    r.summary(info, packet)
    n = reject(r.read, index + b" ", data)
    n += reject(r.read, index, data[:-1])
    n += reject(r.read, index, data[:-1] + bytes([data[-1] ^ 1]))
    for key in ("events", "proofs", "budget", "counts", "identity"):
        n += reject(r.summary, info, dict(packet, **{key: {}}))
    for key in ("roots", "modules"):
        n += reject(r.summary, info, dict(packet, **{key: packet[key][:-1]}))
    proof = dict(packet["proofs"])
    proof[info["target"]] = ["sorryAx"]
    n += reject(r.summary, info, dict(packet, proofs=proof))
    n += reject(r.summary, info, dict(packet, modules=packet["modules"] + [info["terminal"]]))
    print("Rejected", n, "changes to the packet and index", flush=True)
    subprocess.run([sys.executable, "-B", str(r.JOBS / "tests.py"), "--case", "all",
                    "--verify", str(path), "--sha", info["receipt_sha256"]], check=True)


if __name__ == "__main__":
    main()
