import TriangleProduct

noncomputable section

namespace TriangleReturn

open Finset
open scoped RealInnerProductSpace

variable {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype J]

theorem gramCoord (t : Tri E) (b : OrthonormalBasis I ℝ E) (i j : I) :
    gram (coords t b) i j = sliceGram t b (b i) (b j) := rfl

def evaluate (t : Tri E) (b : OrthonormalBasis I ℝ E) (x : E) : ℝ :=
  bilPair (t x) (sliceGram t b) b

theorem evalCoord (t : Tri E) (b : OrthonormalBasis I ℝ E) (i : I) :
    evaluate t b (b i) = graph (coords t b) i := rfl

theorem evalEqual (t : Tri E) (b : OrthonormalBasis I ℝ E) (c : OrthonormalBasis J ℝ E)
    (x : E) : evaluate t b x = evaluate t c x := by
  unfold evaluate
  rw [sliceEqual t b c,bilEqual _ _ b c]

theorem evalExpand (t : Tri E) (b : OrthonormalBasis I ℝ E) (x : E) :
    evaluate t b x = ∑ i, ⟪b i,x⟫ * graph (coords t b) i := by
  simp only [←evalCoord,evaluate,bilPair,mul_sum]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i j =>
    ∑ k, ⟪b i,x⟫ * (t (b i) (b j) (b k)*sliceGram t b (b j) (b k)))]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [←mul_assoc,←sum_mul]
  congr 1
  exact (linExpansion ((t.flip (b j)).flip (b k)) b x).symm

theorem zeroOtherBasis (t : Tri E) (b : OrthonormalBasis I ℝ E)
    (c : OrthonormalBasis J ℝ E) (hb : graph (coords t b)=0) :
    graph (coords t c)=0 := by
  funext i
  rw [←evalCoord,evalEqual t c b,evalExpand t b,hb]
  simp

theorem energyBasis (t : Tri E) (b : OrthonormalBasis I ℝ E)
    (c : OrthonormalBasis J ℝ E) : energy (coords t b) = energy (coords t c) := by
  have hh (i : I) : CubicReturn.mass (coords t b i) =
      ∑ j, ∑ k, t (b i) (c j) (c k)*t (b i) (c j) (c k) := by
    rw [← gramMass]
    exact bilEqual (t (b i)) (t (b i)) b c
  unfold energy
  simp only [hh]
  rw [sum_comm]
  conv_rhs => rw [show ∑ i, CubicReturn.mass (coords t c i) =
    ∑ i, ∑ j, ∑ k, t (c i) (c j) (c k)*t (c i) (c j) (c k) by
      simp only [CubicReturn.mass,coords,pow_two]]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun k _ =>
    linPair ((t.flip (c j)).flip (c k)) ((t.flip (c j)).flip (c k)) b c

end TriangleReturn
