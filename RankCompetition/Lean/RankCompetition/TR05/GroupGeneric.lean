module

public import RankCompetition.TR05.GroupLocal

/-!
Choose the residual ordinary points, tangent base and displacement
simultaneously. The left-inverse tests turn the separately constructed
families into a joint rank certificate.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group


variable {K Q I : Type*}

structure Labels (I : Type*) where
  a : I
  b : I
  s : Finset I
  ne : a ≠ b
  ha : a ∉ s
  hb : b ∉ s

namespace Chart

variable [DecidableEq I] (C : Chart K Q) (H : Labels I)

structure Good (x : I → K → ℝ) : Prop where
  at_base : Apart (C.main (x H.b) (x H.a)) H.s (C.val ∘ x)
  at_row : ∀ i ∈ H.s, Apart (C.side (x i) (x H.b) (x H.a)) (H.s.erase i) (C.val ∘ x)

variable [Fintype K] [Fintype Q]

set_option maxHeartbeats 500000 in
theorem general_main {q : Q} (hq : (C.mask q).card = 2)
    (h : Fintype.card K + 2 + H.s.card ≤ Fintype.card Q) :
    General (fun x : I → K → ℝ => Apart (C.main (x H.b) (x H.a)) H.s (C.val ∘ x)) := by
  have hd : finrank ℝ (ℝ × (K → ℝ) × ℝ) + H.s.card ≤ finrank ℝ (Q → ℝ) := by
    simp only [finrank_prod,finrank_pi,Module.finrank_self]; omega
  obtain ⟨z,hz⟩ := free_points (s:=H.s) (T:=C.main 0 1) C.val C.spans (C.main_inj hq) hd
  let x := Function.update (Function.update z H.a 1) H.b 0
  have hx : Apart (C.main (x H.b) (x H.a)) H.s (C.val ∘ x) := by
    rw [show x H.b = 0 by simp [x],show x H.a = 1 by simp [x,H.ne]]
    apply hz.congr
    intro i hi
    have ha : i ≠ H.a := ne_of_mem_of_not_mem hi H.ha
    have hb : i ≠ H.b := ne_of_mem_of_not_mem hi H.hb
    simp [x,ha,hb]
  refine general_apart (X:=I → K → ℝ) (s:=H.s) (a:=x) (L:=fun x => C.main (x H.b) (x H.a))
    (f:=fun x => C.val ∘ x) ?_ (fun i => C.poly_val (PMap.proj i)) hx
  intro v
  exact ((PMap.smul (.const v.1) (C.poly_val (PMap.proj H.b))).add
    (C.poly_der (PMap.proj H.b) (PMap.const v.2.1))).add
    (PMap.smul (.const v.2.2) (C.poly_quad (PMap.proj H.b) (PMap.proj H.a)))

set_option maxHeartbeats 500000 in
theorem general_side (h : Fintype.card K + 2 + H.s.card ≤ Fintype.card Q)
    (i : I) (hi : i ∈ H.s) :
    General (fun x : I → K → ℝ =>
      Apart (C.side (x i) (x H.b) (x H.a)) (H.s.erase i) (C.val ∘ x)) := by
  have hs := card_pos.mpr ⟨i,hi⟩
  obtain ⟨w,hw⟩ := C.side_inj (by omega)
  have hd : finrank ℝ (ℝ × (K → ℝ) × ℝ × ℝ) + (H.s.erase i).card ≤
      finrank ℝ (Q → ℝ) := by
    simp only [finrank_prod,finrank_pi,Module.finrank_self,card_erase_of_mem hi]; omega
  obtain ⟨z,hz⟩ := free_points (s:=H.s.erase i) (T:=C.side 0 1 w) C.val C.spans hw hd
  let x := Function.update (Function.update (Function.update z H.a w) H.b 1) i 0
  have hx : Apart (C.side (x i) (x H.b) (x H.a)) (H.s.erase i) (C.val ∘ x) := by
    have ha : H.a ≠ i := (ne_of_mem_of_not_mem hi H.ha).symm
    have hb : H.b ≠ i := (ne_of_mem_of_not_mem hi H.hb).symm
    rw [show x i = 0 by simp [x], show x H.b = 1 by simp [x,hb],
      show x H.a = w by simp [x,H.ne,ha]]
    apply hz.congr
    intro j hj
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    have haj : j ≠ H.a := ne_of_mem_of_not_mem hj' H.ha
    have hbj : j ≠ H.b := ne_of_mem_of_not_mem hj' H.hb
    simp [x,hne,haj,hbj]
  refine general_apart (X:=I → K → ℝ) (s:=H.s.erase i) (a:=x) (L:=fun x => C.side (x i) (x H.b) (x H.a))
    (f:=fun x => C.val ∘ x) ?_ (fun j => C.poly_val (PMap.proj j)) hx
  intro v
  exact ((PMap.smul (.const v.1) (C.poly_val (PMap.proj i))).add
    (C.poly_der (PMap.proj i) (PMap.const v.2.1))).add
    ((PMap.smul (.const v.2.2.1) (C.poly_val (PMap.proj H.b))).add
      (PMap.smul (.const v.2.2.2) (C.poly_der (PMap.proj H.b) (PMap.proj H.a))))

set_option maxHeartbeats 500000 in
theorem good [Fintype I] {q : Q} (hq : (C.mask q).card = 2)
    (h : Fintype.card K + 2 + H.s.card ≤ Fintype.card Q) :
    ∃ x : I → K → ℝ, C.Good H x := by
  have hh := General.all (X:=I → K → ℝ) H.s (P:=fun i x =>
      Apart (C.side (x i) (x H.b) (x H.a)) (H.s.erase i) (C.val ∘ x))
      (C.general_side H h)
  obtain ⟨x,h₁,h₂⟩ := (General.and (C.general_main H hq h) hh).some
  exact ⟨x,h₁,h₂⟩

end Chart
end RankCompetition.TR05.Group
