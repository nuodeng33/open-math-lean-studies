"""Exercise the receipt binding and the underlying Lean transcript checker."""
import replay
import test_run13


def main():
    files = replay.read()
    data, result = replay.verify(*files)
    for i in range(len(files)):
        changed = list(files)
        changed[i] += b" "
        test_run13.reject("modified saved file", replay.verify, *changed)
    print("3 modified files rejected")
    test_run13.test(data, files[1], result["receipt"])


if __name__ == "__main__":
    main()
