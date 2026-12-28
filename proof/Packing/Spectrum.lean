module

public import Packing.Tone

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

open Finset Submodule
open scoped BigOperators ComplexConjugate

variable {N u v a b : ℕ} [NeZero N] {ι : Type} [Fintype ι]

abbrev Signal (N : ℕ) := ZMod N → ℂ

def spectrum (N : ℕ) [NeZero N] (v : ℕ) : Submodule ℂ (Signal N) :=
  span ℂ {f | ∃ a b, a ≤ v ∧ b ≤ v ∧ f = tone N a b}

lemma spectrum_mem (ha : a ≤ v) (hb : b ≤ v) : tone N a b ∈ spectrum N v :=
  subset_span ⟨a,b,ha,hb,rfl⟩

lemma spectrum_mono (le : u ≤ v) : spectrum N u ≤ spectrum N v := by
  apply span_le.mpr
  rintro _ ⟨x,y,hx,hy,rfl⟩
  exact spectrum_mem (hx.trans le) (hy.trans le)

lemma spectrum_const (c : ℂ) (N : ℕ) [NeZero N] (v : ℕ) :
    (fun _ : ZMod N => c) ∈ spectrum N v := by
  have he : (fun _ : ZMod N => c) = c • tone N 0 0 := by
    ext t
    simp [tone]
  rw [he]
  exact Submodule.smul_mem _ _ (spectrum_mem (Nat.zero_le _) (Nat.zero_le _))

lemma spectrum_mul : spectrum N u * spectrum N v ≤ spectrum N (u+v) := by
  rw [spectrum,spectrum,Submodule.span_mul_span]
  apply span_le.mpr
  rintro _ ⟨_,⟨a,b,ha,hb,rfl⟩,_,⟨c,d,hc,hd,rfl⟩,rfl⟩
  change tone N a b * tone N c d ∈ spectrum N (u+v)
  rw [tone_mul]
  exact spectrum_mem (by omega) (by omega)

lemma spectrum_product {f g : Signal N} (hf : f ∈ spectrum N u) (hg : g ∈ spectrum N v) :
    f*g ∈ spectrum N (u+v) := spectrum_mul (mul_mem_mul hf hg)

def blend (f : ι → Signal N) : Signal N := fun t => 𝔼 i, f i t

lemma spectrum_blend {f : ι → Signal N} (h : ∀ i, f i ∈ spectrum N u) :
    blend f ∈ spectrum N u := by
  have he : blend f = ((Fintype.card ι:ℂ)⁻¹) • ∑ i, f i := by
    ext t
    rw [blend,Fintype.expect_eq_sum_div_card,Pi.smul_apply,smul_eq_mul,
      Finset.sum_apply,div_eq_inv_mul]
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => h i)

lemma separated {f : Signal N} (hf : f ∈ spectrum N u) (gap : u+a < b ∨ u+b < a)
    (left : u+a < N) (right : u+b < N) : (𝔼 t, f t * tone N a b t) = 0 := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨i,j,hi,hj,rfl⟩ := hg
    change (𝔼 t, (tone N i j * tone N a b) t) = 0
    rw [tone_mul,orthogonality (by omega) (by omega),ite_eq_right (by omega)]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply,add_mul,Finset.expect_add_distrib,hx,hy,add_zero]
  | smul c x _ hx =>
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,←Finset.mul_expect,hx,mul_zero]

end
end MultiplicationBudget.Packing
