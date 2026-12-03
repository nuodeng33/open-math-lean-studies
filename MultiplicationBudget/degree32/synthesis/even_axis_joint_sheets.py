"""Absolute independence of the two horizontal covers, already on a=2."""
from even_axis_pencil import sample
from even_axis_trigonal_terminal import check_point


def possible_orbit_sizes(cycles):
    sums={0}
    for size in cycles:
        sums |= {n+size for n in sums}
    return sums


def main():
    a=2
    types={
        83:[1,3,4,4,5,5,60,80],
        89:[1,10,13,21,44,73],
        97:[1,1,3,8,149],
        101:[1,31,32,98],
        107:[2,19,141],
    }
    possible=set(range(163))
    for p,expected in types.items():
        cycles=sorted(f.degree() for f,*_ in sample(a,3,p))
        assert cycles==expected
        possible &= possible_orbit_sizes(cycles)
    assert possible=={0,162}
    assert 149 in types[97] and types[107]==[2,19,141]
    joint=[
        (3,[4,4,26,55,73],[1,15,22,160]),
        (0,[2,3,18,33,51,55],[3,5,10,19,43,118]),
        (2,[3,4,4,10,12,129],[1,1,2,8,13,49,124]),
    ]
    signs=set()
    for b,first,second in joint:
        old=sorted(f.degree() for f,*_ in sample(a,b,1009))
        assert old==first
        # Includes native reconstruction, unit guards and the full 8x8 derivative.
        check_point(a,b,1009,second)
        signs.add((len(old)%2,len(second)%2))
    assert signs=={(1,0),(0,0),(0,1)}
    print("The three nonzero sign characters all vary on the same a=2 line at prime 1009.")
    print("The two marked covers have geometric joint group S162 times S198.")


if __name__=="__main__":
    main()
