module

public import RA18.SparsePositive
public import RA18.SparseSplitForm
import Mathlib.Tactic.Linarith

/-! A coordinate chart obtained from one winning selection. All
original labels stay in the system. Every change acts on the right by
one invertible matrix. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Positive
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
  {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {I : Finset ι}

def BasisRows (A : Matrix ι (Fin r) ℝ) {I : Finset ι} (u : Fin r ≃ I) : Prop :=
  ∀ (x : Fin r → ℝ) (i : Fin r), (A *ᵥ x) (u i) = x i

omit [DecidableEq ι] in
theorem basis_exists (ha : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i)
    (hc : I.card = r) (hi : Wins A w I) :
    ∃ (u : Fin r ≃ I) (B : Frame r r), IsUnit B ∧ BasisRows (A*B) u := by
  let u := (Fintype.equivFinOfCardEq ((Fintype.card_coe I).trans hc)).symm
  let G : Frame r r := A.submatrix (fun j => (u j).val) id
  have hg : Function.Injective G.mulVec := by
    intro x y he
    by_contra hn
    have hz : G *ᵥ (x-y) = 0 := by rw [mulVec_sub,he,sub_self]
    have he' (i) (h : i ∈ I) : ((A *ᵥ (x-y)) i)^2 = 0 := by
      obtain ⟨j,hj⟩ := u.surjective ⟨i,h⟩
      have hv : (A *ᵥ (x-y)) (u j) = 0 := congrFun hz j
      rw [hj] at hv
      exact sq_eq_zero_iff.mpr hv
    have ht := hi (x-y)
    rw [sum_eq_zero he'] at ht
    exact (cost_pos ha hw (sub_ne_zero.mpr hn)).not_ge ht
  have hu := mulVec_injective_iff_isUnit.mp hg
  refine ⟨u,G⁻¹,isUnit_nonsing_inv_iff.mpr hu,fun x i => ?_⟩
  rw [← mulVec_mulVec]
  change (G *ᵥ (G⁻¹ *ᵥ x)) i = x i
  rw [mulVec_mulVec,mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det G).mp hu),one_mulVec]

variable {u : Fin r ≃ I}

omit [Fintype ι] [DecidableEq ι] in
theorem BasisRows.full (h : BasisRows A u) : Function.Injective A.mulVec := by
  intro x y he
  funext i
  exact (h x i).symm.trans ((congrFun he (u i)).trans (h y i))

theorem budget_sum (w : ι → ℝ) (u : Fin r ≃ I) :
    (∑ i, w (u i)) + ∑ j : ↥(Iᶜ : Finset ι), w j.val = ∑ k, w k := by
  have he := Fintype.sum_equiv u (fun i => w (u i)) (fun j => w j.val) (fun _ => rfl)
  rw [he]
  change (∑ i ∈ I.attach, w i.val) + ∑ j ∈ Iᶜ.attach, w j.val = _
  rw [sum_attach,sum_attach,sum_add_sum_compl]

theorem BasisRows.energy_eq (h : BasisRows A u) (w : ι → ℝ) (x : Fin r → ℝ) :
    energy (cut A Iᶜ) (fun i => w (u i)) (fun j => w j.val) x = gap A w I x := by
  have he (v : ι → ℝ) :
      ∑ i, v (u i) * (x i)^2 = ∑ i ∈ I, v i * ((A *ᵥ x) i)^2 := by
    have hh := Fintype.sum_equiv u (fun i => v (u i) * (x i)^2)
      (fun j => v j.val * ((A *ᵥ x) j.val)^2) (fun i => by rw [h x i])
    exact hh.trans (sum_attach I (fun i => v i * ((A *ᵥ x) i)^2))
  unfold energy gap cost
  change (∑ i, ((fun i => 1-w i) (u i))*(x i)^2) -
    ∑ j ∈ Iᶜ.attach, w j.val * ((A *ᵥ x) j.val)^2 = _
  rw [he (fun i => 1-w i),sum_attach Iᶜ (fun i => w i * ((A *ᵥ x) i)^2),
    ← sum_add_sum_compl I (fun i => w i * ((A *ᵥ x) i)^2)]
  simp only [sub_mul,one_mul,sum_sub_distrib]
  ring

end RA18.Weight.Positive
