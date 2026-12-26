# Independent AI reading of TR03.AllLayers

I reviewed the source and the interfaces in Overlap and OffCarry without running Lean. I found no mathematical mismatch in the finite bound.

The parameter \(r\) here is the projection rank and \(k\) its complement size. Substituting \(m=r-h\) and \(e=h\) in off_carry produces the adjacent factor \((h+1)(h+3)\) and the label factor \(k+h+d\). The uniform majorant uses \(r-h\le r\), \(h\le H\), positive \(d\) and nonnegative layers. Telescoping from \(h=0\) gives \((h!)^2(h+1)(h+2)/2\). The final step \(h+d\le r+1\) prevents unwanted truncation of the natural subtractions. Zero swaps are included correctly.

The shell in Overlap counts ordered pairs of rank-sized subsets with intersection size exactly \(r-h\). Its upper bound follows from the binomially weighted overlap identity and nonnegative principal determinants, retaining singular terms at zero. The two factorials account for the two independent orderings of a swap. The denominator in all_swaps is positive by the explicit positive rank, positive complement size and Cof.mass_positive. At two swaps this matches meanTwo.

What is proved directly is the normalized shell inequality. Identifying it with the determinant sampling experiment uses the real isometry pivot formula. The fixed-order asymptotic constants follow by a suitable diverging \(d=o(k)\). Neither the strict third-moment contradiction nor a sharp answer for general spectra follows from this file alone.
