# Tau Ceti compatibility sources

The selected [upstream revision](https://github.com/TauCetiProject/TauCeti/tree/34fa879e967603321a026f88f7a44de1d8eca45a) is distributed under the [Apache License 2.0](LICENSE). The upstream project targeted Lean 4.37.0-rc2. These sources support this chapter under the pinned Lean 4.37.1 toolchain.

The following files include compatibility edits. The manifest records the original Git object for every selected file. For each edited file it gives a reverse edit list, the exact proof input digest and the distributed digest. The only extra line in the distributed copy is the compatibility notice at its end. Verification checks the notice and both digests before using the exact recorded Lean input.

- [TauCeti.Algebra.DirectSum.Internal](Algebra/DirectSum/Internal.lean)
- [TauCeti.Algebra.Module.Submodule.Map](Algebra/Module/Submodule/Map.lean)
- [TauCeti.Algebra.Polynomial.Laurent.Basic](Algebra/Polynomial/Laurent/Basic.lean)
- [TauCeti.Algebra.Ring.Semireal](Algebra/Ring/Semireal.lean)
- [TauCeti.Analysis.Complex.Circle.Basic](Analysis/Complex/Circle/Basic.lean)
- [TauCeti.Analysis.InnerProductSpace.Projection.Basic](Analysis/InnerProductSpace/Projection/Basic.lean)
- [TauCeti.Analysis.Normed.Module.FiniteDimension](Analysis/Normed/Module/FiniteDimension.lean)
- [TauCeti.CategoryTheory.Subfunctor.Basic](CategoryTheory/Subfunctor/Basic.lean)
- [TauCeti.Data.Int.SumSquares](Data/Int/SumSquares.lean)
- [TauCeti.Data.Nat.Factorization.MulDvd](Data/Nat/Factorization/MulDvd.lean)
- [TauCeti.Geometry.Convex.ConvexSpace.ContractibleSpaceStdSimplex](Geometry/Convex/ConvexSpace/ContractibleSpaceStdSimplex.lean)
- [TauCeti.Geometry.Convex.ConvexSpace.Defs](Geometry/Convex/ConvexSpace/Defs.lean)
- [TauCeti.GroupTheory.Perm.Basic](GroupTheory/Perm/Basic.lean)
- [TauCeti.LinearAlgebra.BilinearForm.Orthogonal](LinearAlgebra/BilinearForm/Orthogonal.lean)
- [TauCeti.LinearAlgebra.Exact](LinearAlgebra/Exact.lean)
- [TauCeti.LinearAlgebra.PerfectPairing.Basis](LinearAlgebra/PerfectPairing/Basis.lean)
- [TauCeti.LinearAlgebra.Projection](LinearAlgebra/Projection.lean)
- [TauCeti.LinearAlgebra.QuadraticForm.Radical](LinearAlgebra/QuadraticForm/Radical.lean)
- [TauCeti.LinearAlgebra.TensorProduct.Basis](LinearAlgebra/TensorProduct/Basis.lean)
- [TauCeti.Topology.Algebra.Module.FiniteDimension](Topology/Algebra/Module/FiniteDimension.lean)
