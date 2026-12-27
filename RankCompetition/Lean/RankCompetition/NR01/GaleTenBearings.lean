module

public import RankCompetition.NR01.GaleTenRotate

/-!
# Two sides carried by one common direction
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Forty

variable {a b c d i j k l p q r s : Fin 40}

open RankCompetition.NR01.Transfer Scene

structure Chain (u v x y : Fin 40) : Prop where
  sep : aligned u v x y
  uv : u ≠ v
  ux : u ≠ x
  uy : u ≠ y
  vx : v ≠ x
  vy : v ≠ y
  xy : x ≠ y

theorem Chain.map (D : Chart) (h : Chain a b i j) :
    Chain (D a) (D b) (D i) (D j) :=
  ⟨D.aligned_on h.sep h.uv h.ux h.uy h.vx h.vy h.xy,
    D.inj.ne h.uv,D.inj.ne h.ux,D.inj.ne h.uy,D.inj.ne h.vx,D.inj.ne h.vy,D.inj.ne h.xy⟩

theorem no_between (a b : Fin 40) : ¬Around a b (a+1) := by
  rw [Chart.length_order,add_sub_cancel_left]
  change ¬(0 < (b-a).val ∧ (b-a).val < 1)
  omega

theorem after_step (h : a ≠ b) (h' : a ≠ b+1) : Around a b (b+1) := by
  rcases around_cases h h' (Cubic.cyclic_step (by decide) b).1 with h|h
  · exact h
  exact (no_between _ _ h.rotate.rotate).elim

theorem Chain.facing (h : Chain a b i j) (hi : nextTo a i) (hj : nextTo b j) :
    (i = a+1 ∧ b = j+1) ∨ (a = i+1 ∧ j = b+1) := by
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · exact (no_between _ _ (h.sep.1.mpr (after_step h.uv h.uy))).elim
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩
  have ht : Around i (i+1) (j+1) :=
    (after_step h.vx h.uv.symm).rotate
  exact (no_between _ _ ((h.sep.1.mp ht.rotate).rotate.rotate)).elim

theorem Chain.between (h : Chain 0 b i j) :
    (i.val < b.val ∧ i.val < j.val ∧ j.val < b.val) ∨
    (b.val < i.val ∧ b.val < j.val ∧ j.val < i.val) := by
  have base (u v : Fin 40) : Around 0 u v ↔ 0 < u.val ∧ u.val < v.val := by
    rw [Chart.length_order,sub_zero,sub_zero]
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  simp only [base] at h₁ h₂
  omega

theorem Chain.same (h : Chain a b i j) (ha : a < b) :
    (a < i ∧ i < b) ↔ (a < j ∧ j < b) := by
  obtain ⟨⟨h₁,_⟩,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  unfold Around at h₁
  omega

theorem Chain.down (h : Chain a b i j) (ha : a < b) (hb : b < i) (hc : b < j) :
    j < i := by
  obtain ⟨⟨_,h₂⟩,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  unfold Around at h₂
  omega

theorem double_order (h : Chain 0 b 1 j) (g : Chain 0 c 1 k)
    (f : Chain b c j k) (hj : b = j+1) :
    1 < k.val ∧ k.val < b.val-1 ∧ b.val < c.val ∧ j.val = b.val-1 := by
  have h₂ := g.between
  have hb := h.uv
  have hc := g.uv
  have hi := h.vx
  have hq := g.vx
  have hjv : j.val = b.val-1 := by
    have he := congrArg Fin.val hj
    rw [Fin.val_add,show (1:Fin 40).val=1 by rfl] at he
    omega
  have h3 : 1 < k.val ∧ k.val < c.val := by
    simp only [show (1:Fin 40).val = 1 by rfl] at h₂
    omega
  have h4 : b.val < c.val := by
    have he := f.sep.1
    unfold Around at he
    have := f.uv
    have := f.vx
    omega
  have h5 : k.val < j.val := by
    have he := f.sep.1
    unfold Around at he
    have := f.xy
    omega
  exact ⟨h3.1,by omega,h4,hjv⟩

def Endpoint (a i u : Fin 40) := (a = u ∧ i = u+1) ∨ (i = u ∧ a = u+1)

theorem step_start (a b : Fin 40) (h : nextTo a b) : ∃ i, Endpoint a b i := by
  rcases h with h|h
  · exact ⟨a,.inl ⟨rfl,h⟩⟩
  exact ⟨b,.inr ⟨rfl,h⟩⟩

theorem Endpoint.diff {u v : Fin 40} (hu : Endpoint a i u) (hv : Endpoint b j v)
    (hab : a ≠ b) (hbi : b ≠ i) (haj : a ≠ j) : u ≠ v := by
  rintro rfl
  rcases hu with ⟨h,h'⟩|⟨h,h'⟩ <;> rcases hv with ⟨g,g'⟩|⟨g,g'⟩
  · exact hab (h.trans g.symm)
  · exact haj (h.trans g.symm)
  · exact hbi (g.trans h.symm)
  exact hab (h'.trans g'.symm)

theorem Endpoint.data {u : Fin 40} (hu : Endpoint a i u) :
    root a + root i = root u + spin 40 * root u ∧
    root a * root i = root u * (spin 40 * root u) := by
  rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [Cubic.step];exact ⟨rfl,rfl⟩
  rw [Cubic.step,add_comm,mul_comm (spin _ * _)]
  exact ⟨rfl,rfl⟩

theorem only_sides (ha : nextTo a i) (hb : nextTo b j) (hc : nextTo c k)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hbi : b ≠ i) (hci : c ≠ i) (hcj : c ≠ j) (haj : a ≠ j) (hak : a ≠ k) (hbk : b ≠ k)
    (he : chordDet (root a) (root i) (root b) (root j) (root c) (root k) = 0) : False := by
  obtain ⟨u,hu⟩ := step_start a i ha
  obtain ⟨v,hv⟩ := step_start b j hb
  obtain ⟨w,hw⟩ := step_start c k hc
  have huv := hu.diff hv hab hbi haj
  have huw := hu.diff hw hac hci hak
  have hvw := hv.diff hw hbc hcj hbk
  have hd : chordDet (root u) (spin 40 * root u) (root v) (spin 40 * root v)
      (root w) (spin 40 * root w) = 0 := by
    unfold chordDet at he ⊢
    rwa [hu.data.1,hu.data.2,hv.data.1,hv.data.2,hw.data.1,hw.data.2] at he
  exact (Cubic.sides_only (by decide) huv hd).elim (Ne.symm huw) (Ne.symm hvw)

theorem common_start {a b i j : Fin 40}
    (h : i = a + 1) (h' : j = b + 1) (g : i = j) : a = b :=
  add_right_cancel ((h.symm.trans g).trans h')

theorem double_unique {x y z u v x' z' : Fin 40}
    (h : Chain x y u v) (g : Chain x z x' z') (h₁ : nextTo x u) (h₂ : nextTo y v)
    (h₃ : nextTo x x') (h₄ : nextTo z z') (hne : u ≠ x') :
    (u = x+1 ∧ y=v+1 ∧ x=x'+1 ∧ z'=z+1) ∨
    (x=u+1 ∧ v=y+1 ∧ x'=x+1 ∧ z=z'+1) := by
  have e := h.facing h₁ h₂
  have f := g.facing h₃ h₄
  rcases e with ⟨e,e'⟩|⟨e,e'⟩ <;> rcases f with ⟨f,f'⟩|⟨f,f'⟩
  · exact (hne (e.trans f.symm)).elim
  · exact .inl ⟨e,e',f,f'⟩
  · exact .inr ⟨e,e',f,f'⟩
  exact (hne (add_right_cancel (e.symm.trans f))).elim

end Forty

end RankCompetition.NR01.Odd.Ten
