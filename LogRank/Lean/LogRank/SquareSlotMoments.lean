module

public import LogRank.SquareSlotRestrict

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {Z X : Type} [Fintype Z] {d D k : ℕ} {v : Key Z D → ℝ} {P : Op Z d}

theorem snapshot_col (h : d ≤ D) (hd : d+d ≤ D) (z : Z → ℝ) (b : Key Z d) :
    (snapshot h (Jet.eval z)).col b =
      Jet.eval z b • clean (Jet.eval z) := by
  funext a
  have he : embed Z h a = empty Z D ↔ a = empty Z d := by
    rw [Subtype.ext_iff,Subtype.ext_iff]
    rfl
  have ht : (embed Z h a).val.length + (embed Z h b).val.length ≤ D :=
    (Nat.add_le_add a.property b.property).trans hd
  change hankel (Jet.eval z) (embed Z h a) (embed Z h b) = _
  simp only [hankel,of_apply,merge_eval _ _ _ ht,he,Pi.smul_apply,smul_eq_mul,clean,present]
  by_cases ha : a = empty Z d
  · simp [ha]
  simp only [ha,ite_false,one_mul]
  exact mul_comm _ _

theorem snapshot_preserved (h : d ≤ D) (hd : d+d ≤ D) (z : X → Z → ℝ)
    (hv : v ∈ Submodule.span ℝ (Set.range (fun i => Jet.eval (d := D) (z i))))
    (hp : ∀ i, P *ᵥ clean (Jet.eval (z i)) = clean (Jet.eval (z i))) :
    P * snapshot h v = snapshot h v := by
  suffices ∀ b, P *ᵥ (snapshot h v).col b = (snapshot h v).col b from
    Matrix.ext fun a b => congrFun (this b) a
  intro b
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i,rfl⟩ := hu
    rw [snapshot_col h hd,mulVec_smul,hp]
  | zero =>
    have hz : (snapshot h 0).col b = 0 := by
      funext a
      simp [col,snapshot,hankel]
    rw [hz,mulVec_zero]
  | add u w _ _ hu hw =>
    have he : (snapshot h (u+w)).col b = (snapshot h u).col b + (snapshot h w).col b := by
      funext a
      simp only [col,snapshot,transpose_apply,submatrix_apply,hankel,of_apply,mulVec_add,Pi.add_apply]
      split_ifs <;> simp
    rw [he,mulVec_add,hu,hw]
  | smul c u _ hu =>
    have he : (snapshot h (c • u)).col b = c • (snapshot h u).col b := by
      funext a
      simp only [col,snapshot,transpose_apply,submatrix_apply,hankel,of_apply,mulVec_smul,Pi.smul_apply]
      split_ifs <;> simp
    rw [he,mulVec_smul,hu]

theorem tail_residual (h : d ≤ D) (hd : d+d ≤ D) (z : X → Z → ℝ)
    (hv : v ∈ Submodule.span ℝ (Set.range (fun i => Jet.eval (d := D) (z i))))
    (hp : ∀ i, P *ᵥ clean (Jet.eval (z i)) = clean (Jet.eval (z i)))
    (hu : Moment.Contractive (1-P)) :
    Angle.mass (hankel (truncate h v) - P*hankel (truncate h v)) ≤
      (D+1) * en (above d v) := by
  have hh := hu.mass (hankel (truncate h v) - snapshot h v)
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,snapshot_preserved h hd z hv hp,
    sub_sub_sub_cancel_right] at hh
  exact hh.trans (snapshot_error h v)

theorem inversion_moments (h : d ≤ D) (hd : d+d ≤ D) (z : X → Z → ℝ)
    (hv : v ∈ Submodule.span ℝ (Set.range (fun i => Jet.eval (d := D) (z i))))
    (hv' : en v ≤ 1) (hp : ∀ i, P *ᵥ clean (Jet.eval (z i)) = clean (Jet.eval (z i)))
    (hu : Moment.Contractive (1-P)) (hP : Moment.Contractive P) (hi : P*P = P)
    {f q : Key Z d → ℝ} (hd' : 1 ≤ d) (hf : en f ≤ 1) (hz : f (empty Z d) = 0)
    (hk : DegreeLE f k) (hkd : 2*k ≤ d) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (ht : (D+1) * en (above d v) ≤ ε^2) (hq : en (q-concat f f) ≤ ε^2)
    (hw : ∀ s, 1 ≤ s → s ≤ k → ∀ H : Op Z d, Moment.Contractive H → P*H = H →
      en (read H q (s+s)) ≤ ε^2*(1+Angle.mass H)) :
    |f ⬝ᵥ truncate h v|^4 ≤ 2^(10*d^3+30*d^2+10*d+27) * ε := by
  have inc : Set.range (fun i => Jet.eval (d := D) (z i)) ⊆
      Set.range (Jet.eval (Z := Z) (d := D)) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨z i,rfl⟩
  have hs : v ∈ Submodule.span ℝ (Set.range (Jet.eval (Z := Z) (d := D))) :=
    Submodule.span_mono inc hv
  exact inversion_measured hd' hf ((truncate_en _ h).trans hv')
    (truncate_central (central_of_span hs) h) hz hk hkd he he' hP hi
    ((tail_residual h hd z hv hp hu).trans ht) hq hw

end LogRank.Square
