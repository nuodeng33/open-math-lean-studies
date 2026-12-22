# Choosing a computation after seeing the target

This directory studies the value of choosing a type of computation adaptively.
Its results are independent of the open six-, seven- and eight-product cases
of MF-25. The distinction between input-dependent choices and continuously
variable parameters is part of the model.

* [Intrinsic strategies and changes of presentation](INTRINSIC.md) proves
  coverage by closed outputs, invariance under specified quotients and a
  test for strict advantage under every norm.
* [The minimum over every continuous presentation](STABLE-CORE.md)
  uses Glaeser refinement and proves that the last refinement can
  change the necessary menu size from one to any prescribed number.
  [Proper realization](PROPER-CORE.md) attains the minimum without
  losing compactness over compact sets or changing homotopy types.
* [Sums of symmetric rank-one terms](SYMMETRIC.md) gives a test of
  what happens to the answer when a zero-weight term retains its
  direction. The two notions of advantage can disagree.
* [Polynomial equations on Hermitian matrices](MATRIX-POLYNOMIAL.md)
  gives an unavoidable advantage under every continuous presentation
  retaining the input matrix and an exact count for an operator norm
  ball or sphere. [Cubic menus](CUBIC-MENUS.md) treats finite Schatten
  norms and reduces the error to ordered integer choices. The
  [transition theorem](CUBIC-TRANSITION.md) determines the limiting
  error and optimal distribution of those choices. A
  [standard-library solver](cubic_menu.py) is included.
* [Rank-one approximation with a binary mode](BINARY-MODE.md)
  classifies all local worst targets of the full real tensor problem
  in size $m\times n\times 2$. It gives a sharp cubic improvement
  away from the optimizing set and a distance bound near that set.
* [All local worst real symmetric binary tensors](BINARY-CLASSIFICATION.md)
  covers every degree $d\ge3$, including the even radial exception
  and the cubic saddle. [All balanced forms](BINARY-BALANCE.md)
  classifies the larger first-order list and computes its norm values.
  The two proofs are independent of the high-degree estimates.
* [Homogeneous maps of the plane](ANGULAR.md) gives a necessary and
  sufficient angular test and a least-degree sextic. Its products
  give a [weighted cube problem](WEIGHTED-CUBE.md) with exponentially
  many necessary strategies at exact coverage.
* [Shared readout spaces](SHARED-READOUT.md) bounds the cost of a finite
  library of computations. It applies to every selected weak factor
  space in the [direction theorem](../MultiplicationBudget/general-degree/PENCIL-SELECTION.md),
  with an exact leading constant under a common-space constraint.
* [Proof and review ledger](AUDIT.md) records dependencies, review limits
  and open questions.

All proofs here are classical unless an explicit verification method is given.
The terms fixed and adaptive refer only to the choice of strategy. A fixed
strategy may still fit its parameters to each target.

[Comparing whole unions through second moments](MOMENT-COMPARISON.md)
gives an exact operator formulation, including all optimal covariance
matrices, and a sufficient rule for transfer across dimensions.
[The polynomial application](../MultiplicationBudget/general-degree/TRANSLATION-ORDER.md)
rules out low translation orders for such a rule. The application
depends on this general theory in one direction only.

[Translated matrices](TRANSLATED-MATRICES.md) proves a common
support rule for signed sums controlled only after translating
the underlying polynomials. Its [application to finite families](../MultiplicationBudget/general-degree/MOMENT-ASCENT.md)
includes arbitrary cancellation at the specified orders.

[Isolated gaps with real prefixes and genuine adjoining products](ISOLATED-GAPS.md)
shows why the joint error implications do not follow from
semialgebraicity, contact balance and extension by one gate. It
is a comparison model and does not contradict the original
circuit conjecture.

[Failure of contact propagation after four products](../MultiplicationBudget/general-degree/PREFIX-CONTACT.md)
keeps real multiplication throughout and admits every continuation.
For the specified pivot cell the maximum dense degree after two
more products is 20, 22 or 24 according to the largest dimension
in a finite union of affine parameter spaces.
