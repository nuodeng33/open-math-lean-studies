# 207. Corrected early-even p=0/r-unit profile with a faster q-pole

**Correction:** the earlier version dropped the frozen order-three coefficient U
in H17 and consequently used h=0 in later rows. The replay wrapper ran the
predecessor rather than this check. The previous exclusion of this faster-q
pole is withdrawn; the corrected replay executes this section directly.

Keep the assumptions of 206 except take q to have a pole with its cube
dominant over t. H18 and the low even equations give a=0, i=−2bl/r and
4b²+3r³=0, with b,l nonzero. Class three is at least e+3 as in 206.
The leading H17 q-cubic coefficient is −64h+24U, giving h=3U/8.
The high27 prefix has u=0 at e+3, and the affine H19 slope at e+3
is 2(v−Ul/8). The q-pole forces that coefficient to vanish.

After these substitutions the original R5/R11 rows, together with
4b²+3r³=0, force rU=8J0 and k=0. Therefore rh=3J0 and v=Ul/8.
R7 and R3 are then consistent. This computation requires no choice
of square root of r and gives a forced profile, not an odd-degree
exclusion. Determine compatibility one layer later. Neither tied poles
nor bounded q,t are handled here.

Run `./replay-outer-beta3-early-even-p0-fast-q.sh` with Python, SymPy and
python-flint.
