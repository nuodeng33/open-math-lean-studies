import DropUnion.SemiDimensionCore
import Mathlib.Algebra.MvPolynomial.Cardinal
open Polynomial MvPolynomial Set Filter Topology
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
namespace MF25.PrefixFreedom
noncomputable section
variable {d : ℕ}
theorem isPoly_mv {f : (Fin d→ℝ)→ℝ} (hf : IsPoly f) :
    ∃ p : MvPolynomial (Fin d) ℝ, ∀ x, MvPolynomial.eval x p=f x := by
  induction hf with
  | const c => exact ⟨MvPolynomial.C c, by intro x;simp⟩
  | linear l =>
    refine ⟨∑ i:Fin d,MvPolynomial.C (l (Pi.single i 1))*MvPolynomial.X i,?_⟩
    intro x
    have hx : (∑ i:Fin d,x i • (Pi.single i 1 : Fin d→ℝ))=x := by
      funext j;simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
    calc
      _ = ∑ i:Fin d,l (Pi.single i 1)*x i := by simp
      _ = l (∑ i:Fin d,x i • (Pi.single i 1 : Fin d→ℝ)) := by simp [map_sum,mul_comm]
      _ = l x := congrArg l hx
  | add _ _ ihf ihg =>
    obtain ⟨p,hp⟩:=ihf;obtain ⟨q,hq⟩:=ihg
    exact ⟨p+q,by intro x;rw [map_add,hp,hq]⟩
  | mul _ _ ihf ihg =>
    obtain ⟨p,hp⟩:=ihf;obtain ⟨q,hq⟩:=ihg
    exact ⟨p*q,by intro x;rw [map_mul,hp,hq]⟩
theorem thin_real_polynomial {A : Set (Fin d→ℝ)} (hs : Semi (fun x=>x∈A))
    (hthin : interior A=∅) : ∃ p : MvPolynomial (Fin d) ℝ,p≠0 ∧ ∀ x∈A,MvPolynomial.eval x p=0 := by
  classical
  obtain ⟨S,hS⟩:=hs
  choose p hp using (fun f : PolyRing (Fin d→ℝ) =>isPoly_mv f.property)
  let T:=S.filter (fun f=>p f≠0)
  let H:=∏ f∈T,p f
  have hH : H≠0 := by
    unfold H
    exact Finset.prod_ne_zero_iff.mpr (fun f hf=>(Finset.mem_filter.mp hf).2)
  refine ⟨H,hH,?_⟩
  intro x hx
  by_contra hnx
  have hn (f : PolyRing (Fin d→ℝ)) (hf:f∈S) (hne:p f≠0) : f.val x≠0 := by
    have hmem : f∈T:=Finset.mem_filter.mpr ⟨hf,hne⟩
    intro hzero
    apply hnx
    unfold H
    rw [map_prod]
    exact Finset.prod_eq_zero hmem (by rw [hp,hzero])
  have hag : ∀ᶠ y in 𝓝 x,Agrees S (point x) (point y) := by
    change ∀ᶠ y in 𝓝 x,∀ f∈S,SameSign (f.val x) (f.val y)
    rw [eventually_all_finset]
    intro f hf
    by_cases hz:p f=0
    · have he (y:Fin d→ℝ) : f.val y=0 := by rw [←hp f y,hz,map_zero]
      exact Filter.Eventually.of_forall (fun y=>by rw [he x,he y])
    · have hc := poly_continuous f.property
      rcases lt_or_gt_of_ne (hn f hf hz) with hneg|hpos
      · filter_upwards [hc.continuousAt (Iio_mem_nhds hneg)] with y hy
        change f.val y < 0 at hy
        exact ⟨iff_of_false (not_lt_of_ge hneg.le) (not_lt_of_ge hy.le),iff_of_true hneg hy⟩
      · filter_upwards [hc.continuousAt (Ioi_mem_nhds hpos)] with y hy
        change 0 < f.val y at hy
        exact ⟨iff_of_true hpos hy,iff_of_false (not_lt_of_ge hpos.le) (not_lt_of_ge hy.le)⟩
  have hA : A∈𝓝 x := Filter.mem_of_superset hag (fun y hy=>(hS x y hy).mp hx)
  have hi : x∈interior A := mem_interior_iff_mem_nhds.mpr hA
  rw [hthin] at hi;exact hi
#print axioms thin_real_polynomial
end
end MF25.PrefixFreedom
