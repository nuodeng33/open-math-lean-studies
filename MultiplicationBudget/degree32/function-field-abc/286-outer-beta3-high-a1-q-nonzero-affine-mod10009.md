> **Retracted as a claim about MF-25:** this calculation used a non-equivalent normalization. See the [audit and correction](315-normalization-correction-and-retraction.md).

# Certified affine guarded exclusion over GF(10009) for the nonzero q-slope scout

**Scope:** finite-field result for necessary equations on the a=1 regular mixed low chart; not a characteristic-zero elimination or a global parity result.

Using the original low rows E6/E10 and mixed system, eliminate the projective ratios L/A and I/A and recover H,K,J,V by Cramer, q by H23 with the nonzero slope, and t by E18. Substitute into the z,w residuals and H17, clear denominators and remove factors supported on the guard A·D·(D−80N_H)·(L+2A). The exact symbolic construction and original z/w/H23/E18 identities are replayed by the script.

Over GF(10009), interpolate the b-resultants of Z/W and Z/H17 in r, ignoring sample points where the b-degree drops. The standard Sylvester degree bounds 3524 and 3196 ensure interpolation uniqueness; eight extra samples independently check each projection. A specialized Euclidean resultant routine is also checked against 30 small exact Sylvester determinants, including both degree orders. The resulting degrees are 1901 and 1775 and the projected gcd has degree 1205. A third Z/guard resultant shows all its projected supports meet a guard or a degree-drop locus, but that alone cannot exclude the open affine chart. Therefore for every one of the 17 irreducible factors, including the factor of degree 106, pass to its finite residue field and compute the actual gcd in b of all three polynomials, using field division in the extension. Strip all components on the guard. No open affine solution survives. Degree drops are treated at the specialized b-fiber itself, not assumed absent.

**Required before any characteristic-zero conclusion:** rule out escape to infinity or specialization onto the guard, e.g. show a good-reduction presentation for a finite proper guarded locus or obtain an exact saturated elimination certificate. Neither this modulus nor any finite collection by itself proves the characteristic-zero assertion. Lower-e and unrelated charts are unaffected.
