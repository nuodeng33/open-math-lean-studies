"""Extra boundary configurations for the tapered construction."""
from general_tapered import small, large


if __name__ == "__main__":
    for args in (
        (2, 0, 0, 3), (3, 0, 1, 3), (1, 1, 0, 1), (2, 2, 0, 1),
        (2, 1, 1, 2), (3, 2, 1, 1), (4, 1, 2, 1), (4, 1, 0, 5),
    ):
        small(*args, eps=31, delta=97)
    for t in (2048, 4096):
        large(t)
