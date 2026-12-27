module

public import RankCompetition.NR01.GaleTenLone

/-!
# The short arc containing three centers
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

theorem to_right : ∀ p : Fin 40, gap p 0 < gap p 39 → p.val ≤ 19 := by decide +kernel

theorem first_gap : ∀ p : Fin 40, 2 ≤ p.val → p.val ≤ 19 → gap 1 p = p.val-1 := by
  decide +kernel

theorem left_smaller : ∀ p : Fin 40, 2 ≤ p.val → p.val ≤ 19 → gap 1 (p-1) ≤ gap 1 p := by
  decide +kernel

theorem interior (hp : p.val ≤ 19) (ha : 1 < a.val) (hb : a.val < p.val)
    (hc : 1 < b.val) (hd : b.val < p.val) : gap a b < gap 1 p := by
  rw [first_gap p (by omega) hp]
  unfold gap
  rw [Chart.delta,Chart.delta]
  split_ifs <;> omega

theorem away (p : Fin 40) (h : ¬Scene.nextTo p 0) (g : ¬Scene.nextTo p 1)
    (h₀ : p ≠ 0) (h₁ : p ≠ 1) : 3 ≤ p.val ∧ p.val < 39 := by
  have h₂ : p ≠ 2 := by rintro rfl;exact g (Or.inr rfl)
  have h₃ : p ≠ 39 := by rintro rfl;exact h (Or.inl (by decide))
  simp only [ne_eq,Fin.ext_iff,show (39:Fin 40).val=39 by rfl,
    show (2:Fin 40).val=2 by rfl,show (1:Fin 40).val=1 by rfl,Fin.val_zero] at h₀ h₁ h₂ h₃
  omega

theorem lower_bound (p : Fin 40) (hp : p.val < 39) : (p+1).val = p.val+1 := by
  rw [Fin.val_add,show (1:Fin 40).val=1 by rfl,Nat.mod_eq_of_lt (by omega)]

end Forty

namespace Scene

open Forty RankCompetition.NR01.Transfer

variable (C : Scene 40) {P : C.Cell} {i j k l m : Label} {D : Chart}

structure Layout (C : Scene 40) (P : C.Cell) (i j l : Label) (D : Chart) : Prop where
  exactL : P.L = {i,j,l}
  hi : i ∈ P.L
  hj : j ∈ P.L
  hl : l ∈ P.L
  ij : i ≠ j
  il : i ≠ l
  jl : j ≠ l
  left : D (C.src P i) = 0
  next : D (C.src P j) = 1
  lower : 2 ≤ (D (C.src P l)).val
  upper : (D (C.src P l)).val ≤ 19
  step : nextTo (C.src P i) (C.src P j)

theorem Layout.other (v : C.Layout P i j l D)
    {a : Fin 40} (ha : a ≠ 0) (hb : a ≠ 1) (hc : a ≠ D (C.src P l)) :
    ∀ t ∈ P.L, D (C.src P t) ≠ a := by
  intro t ht
  rw [v.exactL,mem_insert,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · rw [v.left];exact Ne.symm ha
  · rw [v.next];exact Ne.symm hb
  exact Ne.symm hc

theorem Layout.distance (v : C.Layout P i j l D)
    (h : C.Ready P) (hk : k ∈ P.T) (hf : C.Complete P k) :
    gap 1 (D (C.src P l)) ≤ gap (D (C.dst P j k)) (D (C.dst P l k)) := by
  obtain ⟨w,hw⟩ := C.axis h hk
  have hm := C.contact_mass h (I:=P.L) ⟨i,v.hi,j,v.hj,v.step⟩ (Subset.refl _) hk hf hw
  obtain ⟨r,s,hr,hs,_,_,_,he⟩ := C.ratio h v.hl v.hj hk hw
    (C.launch h v.hl hk (hf _ v.hl)) (C.launch h v.hj hk (hf _ v.hj))
  have hprod : 1 ≤ (1-r*C.p.mass w)*(1-s*C.p.mass w) := by
    apply one_le_mul_of_one_le_of_one_le
    · linarith only [mul_nonpos_of_nonneg_of_nonpos hr.le hm]
    linarith only [mul_nonpos_of_nonneg_of_nonpos hs.le hm]
  have hlt := (chord_score C.three (is_root _) (is_root _)
    ((root_inj _).ne (C.src_ne h v.hj v.hl v.jl))).trans_lt (step_lt C.three)
  have hle := le_mul_of_one_le_left (sub_pos.mpr hlt).le hprod
  rw [← v.next,D.gap_pos,D.gap_pos]
  by_contra! hx
  have hq := shorter hx
  linarith only [he,hle,hq]

theorem layout_order (h : C.Ready P) (v : C.Layout P i j l D)
    (hk : k ∈ P.T) (hf : C.Complete P k) :
    (D (C.src P l)).val < (D (C.dst P l k)).val ∧
    (D (C.dst P l k)).val < (D (C.dst P j k)).val ∧
    (D (C.dst P j k)).val < (D (C.dst P i k)).val := by
  have m := (C.dst_chain h v.hi v.hj hk v.ij (hf _ v.hi) (hf _ v.hj)).map D
  have n := (C.dst_chain h v.hj v.hl hk v.jl (hf _ v.hj) (hf _ v.hl)).map D
  have u := (C.dst_chain h v.hi v.hl hk v.il (hf _ v.hi) (hf _ v.hl)).map D
  rw [v.left,v.next] at m
  rw [v.next] at n
  rw [v.left] at u
  have h₁ : 1 < (D (C.dst P j k)).val ∧
      (D (C.dst P j k)).val < (D (C.dst P i k)).val := by
    have hx := m.between
    have hn := m.ux
    simp only [show (1:Fin 40).val=1 by rfl] at hx
    omega
  have ht : 0 < (D (C.dst P l k)).val := by
    have := u.uy
    omega
  have ho : (1:Fin 40) < D (C.src P l) := v.lower
  have h₂ : 1 < (D (C.dst P l k)).val := by
    have := n.uy
    have he : (1:Fin 40).val=1 := rfl
    omega
  have hg : ¬((1:Fin 40) < D (C.dst P j k) ∧ D (C.dst P j k) < D (C.src P l)) := by
    intro he
    obtain ⟨hu,hv⟩ := (n.same ho).mp he
    exact (Layout.distance C v h hk hf).not_gt
      (interior v.upper h₁.1 he.2 h₂ hv)
  have hjp : D (C.src P l) < D (C.dst P j k) :=
    lt_of_le_of_ne (not_lt.mp fun hh => hg ⟨h₁.1,hh⟩) n.vx
  have hlp : D (C.src P l) < D (C.dst P l k) :=
    lt_of_le_of_ne (not_lt.mp fun hh => hg ((n.same ho).mpr ⟨h₂,hh⟩)) n.vy
  exact ⟨hlp,n.down ho hjp hlp,h₁.2⟩

theorem layout_triple (h : C.Ready P) (v : C.Layout P i j l D)
    (hk : k ∈ P.T) (hf : C.Complete P k) :
    Forty.triple (D (C.src P l)).val (D (C.dst P i k)).val
      (D (C.dst P j k)).val (D (C.dst P l k)).val := by
  obtain ⟨ha,hb,hc⟩ := C.layout_order h v hk hf
  refine ⟨ha,hb,hc,(D (C.dst P i k)).isLt,?_⟩
  have h₁ := D.det (C.dst_det h v.hi v.hj v.hl hk (hf _ v.hi) (hf _ v.hj) (hf _ v.hl))
  rw [v.left,v.next] at h₁
  simp only [root_power,Fin.val_zero,show (1:Fin 40).val=1 by rfl] at h₁
  exact h₁

end Scene

end RankCompetition.NR01.Odd.Ten
