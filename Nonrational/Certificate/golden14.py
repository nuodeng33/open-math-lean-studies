"""The 14-point input to the exact facet enumerator."""
from golden import validate as _validate

L = "XYZABCDEFzdUVW"

# Homogeneous coordinates (q1,q2,q3,u,v), in the order used by the Lean proof.
# The three coordinate forms q1,q2,q3 support facets 17,15,12 respectively.
P = {
    "X": [1, (0, 1), 1, (-2, 1), (0, -3)],
    "Y": [1, 1, 0, -2, (0, -1)],
    "Z": [0, 0, 1, 0, 0],
    "A": [2, (2, -2), (0, 2), (1, -4), (-4, 2)],
    "B": [2, 0, 2, (0, 7), (0, -6)],
    "C": [1, 1, (1, 1), (-2, -1), (-1, -2)],
    "D": [1, 0, 0, 0, 0],
    "E": [0, 1, 0, 0, 0],
    "F": [2, (2, -2), (2, 2), (-1, 2), (-2, -4)],
    "z": [0, 0, (2, 1), -1, 1],
    "d": [1, 0, 0, -1, 2],
    "U": [0, 0, 0, 1, 0],
    "V": [0, 0, 0, 0, 1],
    "W": [0, 1, (6, 4), (-2, -2), -1],
}

facets = [
    "XYABEU", "XYACDd", "XYCE", "XZAFz", "XZCFW", "XZCzW", "XABF",
    "XACDzd", "XBCEFU", "YABDU", "YCEzVW", "YCzdV", "YDEdUV", "ZADFz",
    "ZBDF", "ZBDzdUV", "ZBFUW", "ZEzUVW", "ABDF", "CEFUW",
]
polygons = ["XACDd", "XBEU", "YABU", "YCzV", "ZAFz", "CEFU", "XZCW"]

def validate(points, verbose=True):
    return _validate(L, points, facets, polygons, (14, 48, 54, 20), verbose)


if __name__ == "__main__":
    recovered = validate(P)
    for i, name in enumerate(facets):
        print(i, name, recovered[name])
