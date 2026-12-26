"""The 13-point input to the exact facet enumerator."""
from golden import validate as _validate

L = "XYZABCDEFzUVW"

# Homogeneous coordinates (q1,q2,q3,v,u), with the four coordinate forms
# q1,q2,q3,v supporting facets 0,1,2,3 respectively.
P = {
    "X": [1, (0, 1), 1, (0, 1), -3],
    "Y": [1, 1, 0, 2, (-4, 3)],
    "Z": [0, 0, 1, 0, 0],
    "A": [(1, 1), (0, 1), 1, (0, 2), -3],
    "B": [1, 0, 1, 0, 1],
    "C": [1, 1, 2, (0, 1), (-6, 3)],
    "D": [1, 0, 0, 3, 0],
    "E": [0, 1, 0, 1, 0],
    "F": [2, (2, -2), 4, 0, (1, -7)],
    "z": [0, 0, 1, 4, -1],
    "U": [0, 0, 0, 0, 1],
    "V": [0, 0, 0, 1, 0],
    "W": [0, 1, 4, 0, -3],
}

facets = [
    "ZEzUVW", "ZBDzUV", "YDEUV", "ZBFUW", "ABDF", "CEFUW", "CEzW",
    "XABF", "XADzV", "XBCEFU", "XYABEU", "XYADV", "XYCE", "XYCzV",
    "XZAFz", "XZCFW", "XZCzW", "YABDU", "YCEzV", "ZADFz", "ZBDF",
]
polygons = ["AXDV", "ZzAF", "zVYC", "XCZW", "YABU", "XBEU", "CEFU"]

def validate(points, verbose=True):
    return _validate(L, points, facets, polygons, (13, 46, 54, 21), verbose)


if __name__ == "__main__":
    recovered = validate(P)
    for i, name in enumerate(facets):
        print(i, name, recovered[name])
