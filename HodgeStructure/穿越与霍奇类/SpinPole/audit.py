"""Finite checks on the grading and the one-coordinate chain map."""
for c in range(3,36):
    for r in (1,c-1,c,2*c+1):
        M=c
        for s in range(min(r,c)):
            for p in range(min(r,c)-s):
                j=c-1-s-p
                for a in {0,c-1,c,max(c-s,0)}:
                    for n in {0,r-1-s-p}:
                        weight=c+n-j-s-a
                        assert weight==1+p+n-a<=r-a-s
                        if a+s>=c and r<c:
                            assert weight<0 and a+s+1<c+M
                        if a==c and n==0 and j>=1:
                            assert weight<0 and a+s+1<c+M
for N in range(1,40):
    for n in range(N):
        # Degree in u of the two composites before subtraction.
        first=1+N-1-n
        if n==0:
            assert first==N
        else:
            assert first==(N-1-(n-1))
print("graded bounds and finite-denominator map OK")
