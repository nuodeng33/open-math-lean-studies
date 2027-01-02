module

public import LogRank.CinderDrop
public import LogRank.CinderTop
public import LogRank.CinderRange

/-! Isolate the empty-suffix direction and charge each remaining column at its own energy. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Cinder

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev

variable {Z : Type} [Fintype Z] {d : ℕ}
    {u : Coef Z d} {P H C : Op Z d} {η : ℝ}

private theorem good_columns (hH : Contractive H)
    (hs : ∀ x, en (H *ᵥ x) ≤ 1 →
      let v := down Z d *ᵥ (H *ᵥ x)
      Jade.Target P η v ∧ v (empty Z d) = 0)
    {D : Op Z d} (hD : Contractive D) (i : Key Z d) :
    (H * D) (empty Z d) i = 0 ∧ central ((H * D).col i) ∧
      let v := down Z d *ᵥ (H * D).col i
      Cost (hankel v - P*hankel v) (en ((H * D).col i)*η^2) := by
  have he : (H * D).col i = H *ᵥ D.col i := rfl
  change (H * D).col i (empty Z d) = 0 ∧ _
  rw [he]
  have hc := column_shape (P := P) (η := η) hH hs (column_short hD i)
  exact ⟨hc.1,hc.2,column_cost (H := H) (P := P) (η := η) hs (D.col i)⟩

theorem remove_direction (C H : Op Z d) :
    ∃ (a : Coef Z d) (D : Op Z d), en a ≤ 1 ∧ Contractive D ∧
      H = vecMulVec (H *ᵥ a) a + H * D ∧
      ∀ i, (C * D) (empty Z d) i = 0 := by
  let a := Fold.ray (C (empty Z d))
  have ha : en a ≤ 1 := Fold.ray_le _
  refine ⟨a,1 - vecMulVec a a,ha,remove_short ha,?_,kill_row C (empty Z d)⟩
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_vecMulVec,add_comm,sub_add_cancel]

theorem split (he : kernel u * C = H) (hH : Contractive H)
    (hs : ∀ x, en (H *ᵥ x) ≤ 1 →
      let v := down Z d *ᵥ (H *ᵥ x)
      Jade.Target P η v ∧ v (empty Z d) = 0) :
    ∃ a : Coef Z d, ∃ B : Op Z d, en a ≤ 1 ∧
      H = vecMulVec (H *ᵥ a) a + B ∧ Angle.mass B ≤ Angle.mass H ∧
      (∀ w i, w.val.length = d → B w i = 0) ∧
      (∀ i, B (empty Z d) i = 0) ∧ (∀ i, central (B.col i)) ∧
      ∀ i,
        let v := down Z d *ᵥ B.col i
        Cost (hankel v - P*hankel v) (en (B.col i)*η^2) := by
  obtain ⟨a,D,ha,hD,hdecomp,hz⟩ := remove_direction C H
  have hc := good_columns (P := P) (η := η) hH hs hD
  exact ⟨a,H * D,ha,hdecomp,adv_mass_right hD H,top_zero he D hz,
    fun i => (hc i).1,fun i => (hc i).2.1,fun i => (hc i).2.2⟩

end LogRank.Cinder
