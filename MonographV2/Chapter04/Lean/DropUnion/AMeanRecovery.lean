module
public import DropUnion.CTerminalRecovery
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section

lemma aVPlus_le_V (p : PrefixParams) : VPlus_sub p ≤ V_sub p := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span ⟨i.succ,rfl⟩

lemma aEPlus_le_V (p : PrefixParams) : EPlus_sub ≤ V_sub p := by
  apply Submodule.span_le.mpr
  intro v hv
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv
  rcases hv with rfl|rfl|rfl
  · exact Submodule.subset_span ⟨3,rfl⟩
  · exact Submodule.subset_span ⟨2,rfl⟩
  · exact Submodule.subset_span ⟨1,rfl⟩

lemma aV_mul_mem_V2 (p : PrefixParams) {u v : ℝ[X]} (hu : u ∈ V_sub p) (hv : v ∈ V_sub p) :
    u*v ∈ V2_sub p := Submodule.subset_span ⟨u,hu,v,hv,rfl⟩

lemma aV_le_V2 (p : PrefixParams) : V_sub p ≤ V2_sub p := by
  intro u hu
  have h1 : (1:ℝ[X]) ∈ V_sub p := Submodule.subset_span ⟨0,rfl⟩
  simpa using aV_mul_mem_V2 p hu h1

lemma aM_mem_V2 (p : PrefixParams) (a b ω : ℝ) {P : ℝ[X]} (hP : P ∈ EPlus_sub) :
    M_A_poly p a b ω P ∈ V2_sub p := by
  unfold M_A_poly
  apply aV_mul_mem_V2
  · refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (aEPlus_le_V p hP)
    · exact Submodule.subset_span ⟨5,rfl⟩
    · rw [← Polynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨4,rfl⟩)
  · apply aEPlus_le_V p
    exact (mem_EPlus_iff _).mpr ⟨1,a,b,by simp [monicQuartic,eplusPoly]⟩

def aOld (p : PrefixParams) (a b ω : ℝ) (P : ℝ[X]) :=
  V_sub p ⊔ Submodule.span ℝ ({M_A_poly p a b ω P} : Set ℝ[X])

lemma aOld_le_V2 (p : PrefixParams) (a b ω : ℝ) {P : ℝ[X]} (hP : P ∈ EPlus_sub) :
    aOld p a b ω P ≤ V2_sub p := by
  apply sup_le (aV_le_V2 p)
  exact (Submodule.span_singleton_le_iff_mem _ _).mpr (aM_mem_V2 p a b ω hP)

def aTerminal (M u N : ℝ[X]) := M^2+2*M*u+u^2-N^2

/-- Original A terminal mean is uniquely recovered at the same fifth representative, and
the remaining comparison is exactly the original square map modulo U. -/
theorem aTerminal_mean_recovery (p : PrefixParams) {a b ω : ℝ} {P : ℝ[X]}
    (hP : P ∈ EPlus_sub) (h_om : p.h+a-p.d0 ≠ 0) (hDab : p.D_guard a b ≠ 0)
    {u u' N N' : ℝ[X]} (hu : u ∈ VPlus_sub p) (hu' : u' ∈ VPlus_sub p)
    (hN : N ∈ VPlus_sub p) (hN' : N' ∈ VPlus_sub p)
    (hEq : aTerminal (M_A_poly p a b ω P) u N -
      aTerminal (M_A_poly p a b ω P) u' N' ∈ aOld p a b ω P) :
    u'=u ∧ N^2-N'^2 ∈ aOld p a b ω P := by
  let M := M_A_poly p a b ω P
  have hV := aOld_le_V2 p a b ω hP hEq
  have hsq : ∀ v ∈ VPlus_sub p, v^2 ∈ V2_sub p := by
    intro v hv
    rw [pow_two]
    exact aV_mul_mem_V2 p (aVPlus_le_V p hv) (aVPlus_le_V p hv)
  have hx := Submodule.sub_mem _ hV
    (Submodule.sub_mem _ (Submodule.sub_mem _ (hsq u hu) (hsq u' hu'))
      (Submodule.sub_mem _ (hsq N hN) (hsq N' hN')))
  have h2 : (2:ℝ) • (M*(u-u')) ∈ V2_sub p := by
    convert hx using 1
    unfold aTerminal; rw [poly_smul]; dsimp [M]; rw [map_ofNat]; ring
  have hhalf := Submodule.smul_mem _ (1/2:ℝ) h2
  rw [smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul] at hhalf
  have h := A_mul_mod_V2_injective p hP h_om hDab (Submodule.sub_mem _ hu hu') hhalf
  have huu := sub_eq_zero.mp h
  subst u'
  refine ⟨rfl,?_⟩
  have hneg := Submodule.neg_mem _ hEq
  convert hneg using 1
  unfold aTerminal; ring
#print axioms aTerminal_mean_recovery
end
end MultiplicationBudget.DropUnion
