module

public import RankCompetition.TR05.PencilFrame

/-! Solve all ordinary rows of the linearized mixed join. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Pencil

variable {T I J : Type} [DecidableEq I] [DecidableEq J]
namespace Frame
variable (H : Frame T I J) (D : Motion T I J)

theorem col_zero (h : H.Null D) {l : T} (hl : l ∈ H.s) (i : I) :
    mark i H.o * D.y (H.g l) + mark i H.p * D.v (H.g l) +
      (D.A l * H.L l i + (D.P l i + H.L l i * D.Q l (H.g l))) = 0 ∧
    mark i H.o * D.v (H.g l) +
      (D.B l * H.L l i + H.w l * (D.P l i + H.L l i * D.Q l (H.g l))) = 0 := by
  classical
  have ha := h.lo i (H.g l)
  have hb := h.hi i (H.g l)
  have hz (k) (hk : k ∈ H.s) (hne : k ≠ l) : D.Q k (H.g l) = 0 := (H.off_diag D h hk hl hne).2
  have h₁ : ∑ k ∈ H.s, H.low D k i (H.g l) = H.low D l i (H.g l) := by
    refine sum_eq_single_of_mem l hl ?_
    intro k hk hne
    simp [low,row,H.R_else hl hne,hz k hk hne]
  have h₂ : ∑ k ∈ H.s, H.high D k i (H.g l) = H.high D l i (H.g l) := by
    refine sum_eq_single_of_mem l hl ?_
    intro k hk hne
    simp [high,row,H.R_else hl hne,hz k hk hne]
  have hm : mark (H.g l) H.z = 0 := by simp [mark,H.gz l hl]
  have hn : mark (H.g l) H.q = 0 := by simp [mark,H.gq l hl]
  constructor
  · rw [slice0,h₁] at ha
    simpa [low,row,hm,hn,H.R_at hl] using ha
  · rw [slice1,h₂] at hb
    simpa [high,row,hm,hn,H.R_at hl] using hb

theorem row_zero (h : H.Null D) {l : T} (hl : l ∈ H.s) (j : J) :
    D.x (H.f l) * mark j H.z + D.u (H.f l) * mark j H.q +
      (D.A l * H.R l j + (D.P l (H.f l) * H.R l j + D.Q l j)) = 0 ∧
    D.u (H.f l) * mark j H.z +
      (D.B l * H.R l j + H.w l * (D.P l (H.f l) * H.R l j + D.Q l j)) = 0 := by
  classical
  have ha := h.lo (H.f l) j
  have hb := h.hi (H.f l) j
  have hz (k) (hk : k ∈ H.s) (hne : k ≠ l) : D.P k (H.f l) = 0 := (H.off_diag D h hl hk hne.symm).1
  have h₁ : ∑ k ∈ H.s, H.low D k (H.f l) j = H.low D l (H.f l) j := by
    refine sum_eq_single_of_mem l hl ?_
    intro k hk hne
    simp [low,row,H.L_else hl hne,hz k hk hne]
  have h₂ : ∑ k ∈ H.s, H.high D k (H.f l) j = H.high D l (H.f l) j := by
    refine sum_eq_single_of_mem l hl ?_
    intro k hk hne
    simp [high,row,H.L_else hl hne,hz k hk hne]
  have hm : mark (H.f l) H.o = 0 := by simp [mark,H.fo l hl]
  have hn : mark (H.f l) H.p = 0 := by simp [mark,H.fp l hl]
  constructor
  · rw [slice0,h₁] at ha
    simpa [low,row,hm,hn,H.L_at hl] using ha
  · rw [slice1,h₂] at hb
    simpa [high,row,hm,hn,H.L_at hl] using hb

theorem ordinary_zero (h : H.Null D) {l : T} (hl : l ∈ H.s) :
    D.A l = 0 ∧ D.B l = 0 ∧ (∀ i, D.P l i = 0) ∧ ∀ j, D.Q l j = 0 := by
  have hp := H.col_zero D h hl H.p
  have hq := H.row_zero D h hl H.q
  simp [L,mark,H.op.symm,(H.fp l hl).symm,H.wn l hl] at hp
  simp [R,mark,H.zq.symm,(H.gq l hl).symm,H.wn l hl] at hq
  have hp0 : D.P l H.p = 0 := by tauto
  have hq0 : D.Q l H.q = 0 := by tauto
  have hv : D.v (H.g l) = 0 := by rw [hp0] at hp;simpa using hp.1
  have hu : D.u (H.f l) = 0 := by rw [hq0] at hq;simpa using hq.1
  have h₁ := H.col_zero D h hl H.o
  have h₂ := H.row_zero D h hl H.z
  have h₃ := H.col_zero D h hl (H.f l)
  have ho : H.L l H.o = 1 := by simp [L,mark,(H.fo l hl).symm]
  have hz : H.R l H.z = 1 := by simp [R,mark,(H.gz l hl).symm]
  simp only [hv,hu,h.po l hl,h.qz l hl,ho,hz,H.L_at hl,mul_one,one_mul,mul_zero,
    zero_mul,zero_add,add_zero] at h₁ h₂ h₃
  have hk : D.P l (H.f l) = 0 :=
    (mul_eq_zero.mp (show H.w l * D.P l (H.f l) = 0 by
      linarith [h₃.2,h₁.2])).resolve_left (H.wn l hl)
  have ht : D.Q l (H.g l) = 0 :=
    (mul_eq_zero.mp (show H.w l * D.Q l (H.g l) = 0 by
      linarith [h₃.2,h₂.2])).resolve_left (H.wn l hl)
  have hb : D.B l = 0 := by simpa [ht] using h₁.2
  have ha : D.A l = 0 := by simpa [mark,H.fo l hl,hk,ht] using h₃.1
  exact ⟨ha,hb,fun i => by simpa [hv,hb,ht,H.wn l hl] using (H.col_zero D h hl i).2,
    fun j => by simpa [hu,hb,hk,H.wn l hl] using (H.row_zero D h hl j).2⟩

theorem center_zero (h : H.Null D) :
    D.a = 0 ∧ D.b = 0 ∧ D.c = 0 ∧
    (∀ i, D.x i = 0) ∧ (∀ j, D.y j = 0) ∧ (∀ i, D.u i = 0) ∧ ∀ j, D.v j = 0 := by
  have sz₀ (i j) : ∑ k ∈ H.s, H.low D k i j = 0 := by
    apply sum_eq_zero
    intro k hk
    obtain ⟨ha,_,hp,hq⟩ := H.ordinary_zero D h hk
    simp [low,row,ha,hp,hq]
  have sz₁ (i j) : ∑ k ∈ H.s, H.high D k i j = 0 := by
    apply sum_eq_zero
    intro k hk
    obtain ⟨_,hb,hp,hq⟩ := H.ordinary_zero D h hk
    simp [high,row,hb,hp,hq]
  have lo := h.lo
  have hi := h.hi
  simp only [slice0,slice1,sz₀,sz₁,add_zero] at lo hi
  have ha : D.a = 0 := by simpa [mark,h.xo,h.yz,h.uo,h.vz] using lo H.o H.z
  have hb : D.b = 0 := by simpa [mark,h.uo,h.vz,H.op,H.zq] using hi H.o H.z
  have hw : D.u H.p + D.v H.q = 0 := by
    simpa [mark,H.op.symm,H.zq.symm] using lo H.p H.q
  have hu : D.c + D.u H.p = 0 := by
    simpa [mark,H.op.symm,hb] using hi H.p H.z
  have hv : D.c + D.v H.q = 0 := by
    simpa [mark,H.zq.symm,hb] using hi H.o H.q
  have hc : D.c = 0 := by linarith
  refine ⟨ha,hb,hc,?_,?_,?_,?_⟩
  · intro i
    simpa [ha,mark,H.zq,h.yz,h.vz] using lo i H.z
  · intro j
    simpa [ha,mark,H.op,h.xo,h.uo] using lo H.o j
  · intro i
    simpa [hb,hc,h.vz,mark] using hi i H.z
  · intro j
    simpa [hb,hc,h.uo,mark] using hi H.o j

end Frame
end RankCompetition.TR05.Pencil
