"""Mutation tests for the cross-project consistency checks."""

import base64
import zlib
import replay as r


def reject(action):
    try:
        action()
    except ValueError:
        return
    raise RuntimeError("invalid evidence accepted")


def main():
    pins = r.load(r.HERE / "Pins.json")
    first = next(iter(pins))
    reject(lambda: r.collect({**pins, first: ["0" * 64] * 2}))
    mapping = {}
    r.agree(mapping, "M", "a", "test")
    r.agree(mapping, "M", "a", "test")
    reject(lambda: r.agree(mapping, "M", "b", "test"))
    reject(lambda: r.tsv(["name"], [["one", "two"]]))
    reject(lambda: r.tsv(["name"], [["one\ntwo"]]))
    reject(lambda: r.line_number(b"theorem a := 1\ntheorem a := 2", "a"))
    reject(lambda: r.source("X", "..", "source", "", {}))
    reject(lambda: r.book_section("unknown", "a", "b"))
    reject(lambda: r.outputs(base64.b64encode(zlib.compress(b"{}") + b"tail")))
    reject(lambda: r.check_ordered({}, {}, set()))
    rows = {str(i): [4, 3] for i in range(3227)}
    files = {k: "a" * 64 for k in rows}
    objects = {k: {".olean": "b" * 64} for k in rows}
    axioms = {str(i): ["propext"] for i in range(1626)}
    r.validate(rows, objects, axioms, files)
    reject(lambda: r.validate({**rows, "0": [1, 2]}, objects, axioms, files))
    reject(lambda: r.validate(rows, {**objects, "0": {}}, axioms, files))
    reject(lambda: r.validate(rows, {**objects, "0": {".olean": "x"}}, axioms, files))
    reject(lambda: r.validate(rows, objects, {**axioms, "0": ["new_axiom"]}, files))
    reject(
        lambda: r.validate(
            rows, objects, {**axioms, "0": ["propext", "propext"]}, files
        )
    )
    reject(lambda: r.validate(rows, objects, dict(list(axioms.items())[1:]), files))
    reject(lambda: r.validate(rows, objects, axioms, {**files, "missing": "f" * 64}))
    print("Statement register rejection tests", 16)


if __name__ == "__main__":
    main()
