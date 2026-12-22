"""Replay both fixed-family certificates. No solver is called."""
import fixed_roots
import fixed_volume


def main():
    if not __debug__:
        raise SystemExit("Enable assertions. Do not use python -O.")
    fixed_roots.check()
    fixed_volume.check()
    print("B-EXCHANGE (17) on the stated open charts, 921 + 1050 = 1971")


if __name__ == "__main__":
    main()
