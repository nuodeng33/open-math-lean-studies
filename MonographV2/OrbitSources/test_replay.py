"""Cross-check the exact arithmetic and require source agreement."""

import replay
from arithmetic import Matrix, Polynomial


def reject(action):
    try:
        action()
    except (ValueError, ArithmeticError):
        return
    raise RuntimeError("expected rejection")


def main():
    data = replay.generated()
    disk, table = replay.inputs()
    replay.check(data, disk, table)
    for k in sorted(disk):
        reject(lambda: replay.check({**data, k: data[k] + b" "}, disk, table))
        reject(
            lambda: replay.check(data, disk, {**table, k[:-5]: ["source", "0" * 64]})
        )
    reject(lambda: replay.check(dict(list(data.items())[1:]), disk, table))
    reject(lambda: replay.check(data, {**disk, "Unexpected.lean": b""}, table))
    x = Polynomial([0, 1])
    assert ((x**6 - x + 5) % (x**2 + 1)) == 4 - x
    assert (x**7 - 3 * x**2 + 1).derivative() == 7 * x**6 - 6 * x
    assert Matrix([[0, 2], [1, 3]]).det() == -2
    assert Matrix([[1, 3], [2, 6]]).det() == 0
    a = Matrix([[0, 2], [1, 3]], 101)
    assert a.inv() * a == a * a.inv() == Matrix([[1, 0], [0, 1]], 101)
    reject(lambda: Matrix([[1, 3], [2, 6]], 101).inv())
    reject(lambda: Matrix([[2]]).inv())
    reject(lambda: Matrix([[1], [2]]))
    reject(lambda: x**3 % (2 * x + 1))
    print("Source and arithmetic rejection tests", 2 * len(data) + 6)


if __name__ == "__main__":
    main()
