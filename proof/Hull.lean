module
public import Support
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology

@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Finset Set
variable {s : ℕ}
noncomputable section
def vertex (τ : Word s) : Fin s → ℝ := fun i => signBit (τ i)
def menuHull (T : Finset (Word s)) : Set (Fin s → ℝ) := convexHull ℝ (vertex '' (↑T : Set (Word s)))
def cubeBox (s : ℕ) (c : ℝ) : Set (Fin s → ℝ) := {x | ∀ i, |x i| ≤ c}
theorem support_unnormalized (hs : 0<s) (T : Finset (Word s)) (ht : T.Nonempty) (D : ℝ) :
    sSup (cubeValues T ht) ≤ D ↔ ∀ z : Fin s → ℝ,
      ∃ τ ∈ T, (1-2*D) * (∑ i,|z i|) ≤ cutValue z τ := by
  rw [support_criterion hs]
  constructor
  · intro h z
    let L := ∑ i, |z i|
    have hn : 0 ≤ L := Finset.sum_nonneg fun i _ => abs_nonneg _
    by_cases hL : L=0
    · have he i : z i = 0 := by
        have hh := Finset.single_le_sum (s:=univ) (f:=fun i => |z i|) (fun i _ => abs_nonneg _) (mem_univ i)
        change |z i| ≤ L at hh
        exact abs_nonpos_iff.mp (hL ▸ hh)
      obtain ⟨τ,hτ⟩ := ht; exact ⟨τ,hτ,by simp [cutValue,he]⟩
    · have hp := lt_of_le_of_ne hn (Ne.symm hL)
      have hu : (∑i, |z i / L|)=1 := by
        simp only [abs_div,abs_of_pos hp,←Finset.sum_div];exact div_self hL
      obtain ⟨τ,hτ,hh⟩ := h _ hu
      have hh' : cutValue (fun i => z i/L) τ = cutValue z τ /L := by
        simp only [cutValue,Finset.sum_div]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hh'] at hh
      exact ⟨τ,hτ,(le_div_iff₀ hp).mp hh⟩
  · intro h z hz
    obtain ⟨τ,hτ,hh⟩ := h z
    exact ⟨τ,hτ,by simpa [hz] using hh⟩

def dotLin (z : Fin s → ℝ) : (Fin s → ℝ) →ₗ[ℝ] ℝ := ∑ i, z i • LinearMap.proj i
theorem dotLin_apply (z x : Fin s → ℝ) : dotLin z x = ∑ i, z i * x i := by
  simp [dotLin,LinearMap.sum_apply,LinearMap.smul_apply]
theorem dual_sum (f : StrongDual ℝ (Fin s → ℝ)) (x : Fin s → ℝ) :
    f x = ∑ i, f (Pi.single i (1:ℝ)) * x i := by
  have he : ∑ i, x i • (Pi.single i (1:ℝ) : Fin s → ℝ) = x := by
    simpa only [←Pi.single_smul,smul_eq_mul,mul_one] using (LinearMap.sum_single_apply (fun _ : Fin s => ℝ) x)
  calc
    f x = f (∑i, x i • (Pi.single i (1:ℝ) : Fin s → ℝ)) := congrArg _ he.symm
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul]; apply Finset.sum_congr rfl; intro; intros; ring

/-- WEIGHTED-CUBE (3), for the actual menu loss, the solid scaled cube, and the
ordinary convex hull of deterministic Boolean decoder words. -/
theorem convex_hull_criterion (hs : 0<s) (T : Finset (Word s)) (ht : T.Nonempty)
    {D : ℝ} (hD : D ≤ 1/2) :
    sSup (cubeValues T ht) ≤ D ↔ cubeBox s (1-2*D) ⊆ menuHull T := by
  rw [support_unnormalized hs]
  have hc : 0 ≤ 1-2*D := by linarith
  constructor
  · intro h x hx
    by_contra hbad
    have hf : ((vertex : Word s → (Fin s → ℝ)) '' (↑T : Set (Word s))).Finite := T.finite_toSet.image _
    obtain ⟨f,b,hleft,hright⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) (hf.isCompact_convexHull ℝ).isClosed hbad
    let z : Fin s → ℝ := fun i => f (Pi.single i (1:ℝ))
    obtain ⟨τ,hτ,hh⟩ := h z
    have hz : cutValue z τ = f (vertex τ) := (dual_sum f _).symm
    have hlu := hleft (vertex τ) (subset_convexHull ℝ _ ⟨τ,hτ,rfl⟩)
    have hu : f x ≤ (1-2*D) * ∑ i,|z i| := by
      rw [dual_sum f x,Finset.mul_sum]
      apply Finset.sum_le_sum; intro i _
      change z i * x i ≤ (1-2*D) * |z i|
      calc
        _ ≤ |z i * x i| := le_abs_self _
        _ = _ := abs_mul _ _
        _ ≤ |z i| * (1-2*D) := mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)
        _ = _ := mul_comm _ _
    linarith
  · intro h z
    obtain ⟨τ,hτ,hm⟩ := exists_mem_eq_sup' ht (cutValue z)
    let M := T.sup' ht (cutValue z)
    have hhalf : menuHull T ⊆ {x | dotLin z x ≤ M} := by
      apply convexHull_min _ (convex_halfSpace_le (dotLin z).isLinear _)
      rintro y ⟨t,ht',rfl⟩
      change dotLin z (vertex t) ≤ M
      rw [dotLin_apply];exact Finset.le_sup' (f:=cutValue z) ht'
    let x : Fin s → ℝ := fun i => if 0 ≤ z i then 1-2*D else -(1-2*D)
    have hx : x ∈ cubeBox s (1-2*D) := by
      intro i; dsimp only [x]; split
      · exact (abs_of_nonneg hc).le
      · rw [abs_neg,abs_of_nonneg hc]
    have hdot : dotLin z x = (1-2*D)*∑i,|z i| := by
      rw [dotLin_apply,Finset.mul_sum];apply Finset.sum_congr rfl;intro i _
      dsimp [x];split
      · rename_i hi; rw [abs_of_nonneg hi,mul_comm]
      · rename_i hi; rw [abs_of_neg (lt_of_not_ge hi)];ring
    have hk : dotLin z x ≤ M := hhalf (h hx)
    exact ⟨τ,hτ,hdot ▸ hm ▸ hk⟩
end
end StructureCompetition.Angular.WeightedCube
