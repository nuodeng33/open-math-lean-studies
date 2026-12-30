import LiftIntrinsic
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace SharedLift
open Set Module
noncomputable section

variable {I : Type*}

theorem vary (b : Basis I ℚ ℝ) (r : ℝ) :
    Continuous (fun g : I → ℝ => (b.constr ℚ g) r) := by
  simp only [Basis.constr_apply, Finsupp.sum, Rat.smul_def]
  exact continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_apply _)

theorem rationalOn (b : Basis I ℚ ℝ) (v : I → ℚ) (r : ℝ) :
    (((b.constr ℚ v) r : ℚ) : ℝ) = (b.constr ℚ (fun i => (v i : ℝ))) r := by
  simp only [Basis.constr_apply, Finsupp.sum, Rat.smul_def, Rat.cast_id,
    Rat.cast_sum, Rat.cast_mul]

theorem positiveMap (s : Finset ℝ) (hs : ∀ x ∈ s, 0 < x) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, ∀ x ∈ s, 0 < f x := by
  let I := Free.ChooseBasisIndex ℚ ℝ
  let b : Basis I ℚ ℝ := Free.chooseBasis ℚ ℝ
  let G (x : ℝ) := {v : I → ℝ | 0 < b.constr ℚ v x}
  have ho : IsOpen (⋂ x ∈ s, G x) :=
    isOpen_biInter_finset fun x _ => isOpen_lt continuous_const (vary b x)
  have hn : (⋂ x ∈ s, G x).Nonempty := by
    refine ⟨b,mem_iInter₂.mpr fun x hx => ?_⟩
    change 0 < b.constr ℚ b x
    rw [Basis.constr_apply, ← Finsupp.linearCombination_apply, b.linearCombination_repr]
    exact hs x hx
  have dr : DenseRange (fun t : I → ℚ => fun i => (t i : ℝ)) :=
    DenseRange.piMap (X:=fun _ : I => ℚ) (Y:=fun _ => ℝ)
      (f:=fun _ => Rat.cast) fun _ => Rat.denseRange_cast
  obtain ⟨v,hv⟩ := dr.exists_mem_open ho hn
  refine ⟨b.constr ℚ v,fun x hx => ?_⟩
  have eh := mem_iInter₂.mp hv x hx
  exact (Rat.cast_pos (K:=ℝ)).mp ((rationalOn b v x).symm ▸ (show
    0 < (b.constr ℚ (fun i => (v i : ℝ))) x from eh))

theorem finiteRetraction (s : Finset ℝ) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 = 1 ∧ (∀ q : ℚ, f (q:ℝ) = q) ∧
      (∀ x ∈ s, 0 < x → 0 < f x) ∧ (∀ x ∈ s, 0 ≤ x → 0 ≤ f x) := by
  classical
  let u := s.filter fun x => 0 < x
  have hs : ∀ x ∈ insert (1:ℝ) u, 0 < x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact one_pos
    · exact (Finset.mem_filter.mp h).2
  obtain ⟨F,hF⟩ := positiveMap _ hs
  have ht : 0 < F 1 := hF 1 (Finset.mem_insert_self _ _)
  let f := (F 1)⁻¹ • F
  have e : f 1 = 1 := inv_mul_cancel₀ ht.ne'
  have h (x : ℝ) (hx : x ∈ s) (hp : 0 < x) : 0 < f x :=
    mul_pos (inv_pos.mpr ht) (hF x (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx,hp⟩)))
  refine ⟨f,e,?_,h,?_⟩
  · intro q
    have p : (q:ℝ) = q • (1:ℝ) := by simp [Rat.smul_def]
    rw [p,map_smul,e,smul_eq_mul,mul_one]
  · intro x hx hp
    rcases hp.eq_or_lt with h0|h0
    · rw [← h0,map_zero]
    · exact (h x hx h0).le

end
end SharedLift
