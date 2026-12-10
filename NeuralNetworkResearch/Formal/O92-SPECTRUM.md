# Lean verification of the O92 divergence obstruction

[MAISSingleNeuronSpectrum.lean](MAISSingleNeuronSpectrum.lean) formalizes the
qualitative divergence obstruction in the [O92 analysis](../MAIS-O92/ALIGNMENT-REGIMES.md).
The main theorem is `MAIS.SingleNeuronSpectrum.TrajectoryConditions.no_single_frequency`.
For prime $p\ge5$, a diverging trajectory with a convergent normalized direction
and the stated ReLU trajectory properties cannot have all three limiting blocks
in the same nonzero real Fourier class.

## ReLU trajectory hypotheses

The profiles are real-valued functions on `ZMod p`, and the training target of
cell $(a,b)$ is $a+b$. The record `TrajectoryConditions` requires the squared
scale $R(t)^2$ to be the total squared parameter norm, conservation of the
difference of input coordinate sums, conservation of the output coordinate
sum, conservation of the input-minus-output squared norm, a uniform bound on
the unaveraged full-table cross-entropy, and eventual constancy of each input
coordinate whose whole row or column stays strictly inactive on a tail. The
theorem also takes $R(t)\to\infty$ and coordinatewise convergence of the three
profiles rescaled by $R(t)^{-1}$.

The formalization starts with these trajectory facts. The derivation of the
conservation, loss bound and freezing laws from the Clarke gradient inclusion
is given in the [O92 analysis](../MAIS-O92/ALIGNMENT-REGIMES.md).

## What Lean proves

- `cellLoss_lower` bounds every ReLU gate times its gap to any label by the
  cell's log-sum-exp cross-entropy. `cellLoss_le_tableLoss` bounds the cell
  loss by the full-table loss.
- `TrajectoryConditions.limitConditions` divides the conserved identities
  by the appropriate powers of $R(t)$. It also proves that each strictly
  positive limiting gate has a maximizing output label and that an entirely,
  strictly inactive limiting row or column has a zero input coordinate.
- `LimitConditions.halfEnergy` gives squared output norm $1/2$ and combined
  squared input norm $1/2$. `LimitConditions.outputNonconstant` uses the
  vanishing output mean. `LimitConditions.extrema` proves
  $\min U=-\max V<0$ and $\min V=-\max U<0$.
  `LimitConditions.minMultiplicity` gives at least
  $p-|\operatorname{argmax} W|$ minima of $U$, and the same result for $V$
  follows by swapping the inputs.
- `sinusoid_level_card_le_two` proves the bound of two points in any level of
  $c+A\cos(2\pi ka/p)+B\sin(2\pi ka/p)$ for a nonzero frequency $k$
  and $(A,B)\ne(0,0)$. The angle uses the canonical representative of $ka$
  modulo $p$. Multiplication by $k$ and the unit-circle sample map are
  injective. The unit-circle identity leaves at most two values of the
  perpendicular coordinate at any fixed value of the sinusoid.
- `LimitConditions.no_single_frequency` combines these facts. If $W$ lies
  in the Fourier class, at most two output coordinates maximize it. The
  nonconstant $U$ must then have at least three minima, which rules out its
  membership in the class.

The quantitative energy gap, finite-endpoint analysis and Gaussian basin
probabilities remain in the mathematical analysis. The Lean statements use
the constant-plus-sinusoid description of a real Fourier class.

## Verification

The [verification log](verification-spectrum.txt) records the Lean 4.24.0
command, the pinned dependency revisions, the source hash and the axiom
reports. The module builds directly with the pinned cache and keeps the shared
Lake target list as it was.
