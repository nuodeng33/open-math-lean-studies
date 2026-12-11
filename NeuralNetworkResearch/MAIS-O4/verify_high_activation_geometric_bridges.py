"""Exact geometric donor replays from activation .96 to .966."""

import argparse
from pathlib import Path
from subprocess import run
from sys import executable


COMMON_FLAGS = (
    "--row-efficiency --upper-hinge --tilted-local --activation-polynomial "
    "--nonnegative-offset --merge-efficiency-donors --asymmetric-donor-bins 6 "
    "--adaptive-donor-contrast --reference-subdivisions 64"
).split()

# Each table gives efficiency cutoff, allowable slack, and the six donor widths.
REPLAYS = {
    "prefix": (
        (
            ".96 .965 --width 1/4000 --slab-break .964625 --prefix-end .96475 "
            "--local-bias-slope 49/25 --tilted-local-box .0044 .0018 --tied-ratio-cap 27"
        ).split(),
        """
        .615 .0000029 .132 .132 .132 .026 .022 .016
        .575 .0000105 .132 .070 .104 .106 .030 .022
        .5375 .0000223 .108 .086 .088 .044 .036 .022
        .5025 .0000370 .126 .090 .064 .056 .030 .022
        .4725 .0000538 .102 .082 .072 .054 .036 .022
        .4475 .0000699 .102 .088 .068 .048 .032 .022
        .425 .0000867 .110 .080 .062 .054 .038 .024
        .405 .0001032 .112 .088 .078 .056 .036 .022
        .385 .0001210 .122 .092 .076 .056 .036 .022
        .3675 .0001391 .106 .090 .074 .050 .032 .020
        .3475 .0001608 .106 .090 .072 .050 .034 .020
        .325 .0001875 .112 .094 .080 .050 .034 .020
        .2975 .0002225 .106 .098 .076 .050 .034 .018
        .26 .0002784 .110 .096 .072 .054 .034 .018
        .2025 .0003787 .114 .092 .070 .054 .034 .018
        .1 .0006159 .118 .096 .076 .056 .038 .018
        """,
    ),
    "tightened": (
        (
            ".96475 .965 --width 1/8000 --slab-break .9649375 --prefix-end .9649375 "
            "--local-bias-slope 49/25 --tilted-local-box .0044 .0011 --tied-ratio-cap 27"
        ).split(),
        """
        .615 0.00000290 .132 .132 .132 .026 .022 .016
        .575 0.00001043 .132 .070 .104 .106 .030 .022
        .5375 0.00002230 .108 .086 .088 .044 .036 .022
        .5025 0.00003700 .126 .090 .064 .056 .030 .022
        .4725 0.00005275 .102 .082 .072 .054 .036 .022
        .4475 0.00006924 .102 .088 .068 .048 .032 .022
        .425 0.00008547 .110 .080 .062 .054 .038 .024
        .405 0.00010210 .112 .088 .078 .056 .036 .022
        .385 0.00011866 .122 .092 .076 .056 .036 .022
        .3675 0.00013670 .106 .090 .074 .050 .032 .020
        .3475 0.00015783 .106 .090 .072 .050 .034 .020
        .325 0.00018380 .112 .094 .080 .050 .034 .020
        .2975 0.00021850 .106 .098 .076 .050 .034 .018
        .26 0.00027283 .110 .096 .072 .054 .034 .018
        .2025 0.00037001 .114 .092 .070 .054 .034 .018
        .1 0.00061590 .118 .096 .076 .056 .038 .018
        """,
    ),
    "join": (
        (
            ".9649375 .965 --width 1/16000 "
            "--local-bias-slope 981/500 --tilted-local-box .0044 .0010 --tied-ratio-cap 28"
        ).split(),
        """
        0.6175 0.00000260 0.132 0.042 0.044 0.046 0.032 0.026
        0.5775 0.00000980 0.082 0.128 0.098 0.042 0.034 0.020
        0.5400 0.00002060 0.132 0.092 0.098 0.042 0.038 0.024
        0.5075 0.00003441 0.096 0.104 0.072 0.044 0.034 0.024
        0.4775 0.00004950 0.132 0.114 0.080 0.044 0.034 0.022
        0.4525 0.00006507 0.116 0.094 0.072 0.050 0.032 0.022
        0.4300 0.00008097 0.118 0.084 0.066 0.052 0.036 0.024
        0.4100 0.00009705 0.120 0.094 0.070 0.046 0.034 0.022
        0.3900 0.00011447 0.100 0.100 0.072 0.046 0.032 0.022
        0.3700 0.00013439 0.108 0.092 0.076 0.050 0.034 0.022
        0.3475 0.00015768 0.108 0.086 0.072 0.050 0.034 0.020
        0.3225 0.00018725 0.110 0.092 0.078 0.050 0.034 0.020
        0.2900 0.00023017 0.120 0.086 0.068 0.052 0.034 0.020
        0.2425 0.00030172 0.116 0.092 0.074 0.050 0.036 0.018
        0.1650 0.00042822 0.114 0.094 0.074 0.054 0.036 0.018
        0.0500 .00059 0.124 0.102 0.080 0.058 0.040 0.020
        """,
    ),
}

TAIL_TILT = "--local-bias-slope 981/500 --tilted-local-box .0044 .0010 --tied-ratio-cap 28"
TAIL_REPLAYS = {
    "first-tail": ".965 .966 --width 1/8000 --prefix-end .965125",
    "tail-prefix": (
        ".965125 .966 --width 1/8000 --slab-break .9658125 --slab-break .965828125 --prefix-end .965828125"
    ),
    "rotation-head": ".965828125 .966 --width 1/8192 --prefix-end .9659140625 --projected-donor-rotation",
    "rotation-tail": (
        ".9659140625 .966 --width 1/8192 --slab-break .965935546875 --slab-break .96595703125 "
        "--projected-donor-rotation"
    ),
}
REPLAYS.update({piece: ((flags + " " + TAIL_TILT).split(), REPLAYS["join"][1])
               for piece, flags in TAIL_REPLAYS.items()})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--piece", choices=REPLAYS)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")

    verifier = Path(__file__).with_name("verify_equilateral_tangent_slab.py")
    pieces = (args.piece,) if args.piece else REPLAYS
    for piece in pieces:
        flags, table = REPLAYS[piece]
        command = [executable, "-B", str(verifier), *flags, *COMMON_FLAGS, "--jobs", str(args.jobs)]
        for row in table.strip().splitlines():
            cutoff, slack, *widths = row.split()
            command.extend(["--efficiency-deficit-tier", cutoff, slack, "--asymmetric-donor-widths", *widths])
        print(f"Replaying {piece}", flush=True)
        result = run(command, check=False)
        if result.returncode:
            raise SystemExit(result.returncode)


if __name__ == "__main__":
    main()
