import RankCompetition.TR05.Slices

/-! Derivatives not visible in the first two slices are detected by
varying one outside coordinate together with the two label modes. -/

set_option autoImplicit false
noncomputable section

open NLA.Statements.TR06
open Set MeasureTheory
open scoped ENNReal
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ}

open Filter NLA.TR06.Segre
open scoped Topology

namespace Pair
variable {p : Entry n} {a b : Fin r}
open Finset
open RankCompetition.TR05.Pencil

namespace Layout

variable (H : Layout n r)
variable (z : Space H.p r)

theorem remainder (h : H.LineZero z) (D : Fin d) (hB : D ≠ H.B) (hC : D ≠ H.C)
    (i : Fin (n D)) (hi : i ≠ H.p D) (hs : ∀ l, H.profile l D i = 0)
    (j : Fin (n H.B)) (k : Fin (n H.C)) :
    move z H.a D i * mark j (H.p H.B) * mark k (H.p H.C) +
    move z H.b D i * (mark j (H.f H.b) * mark k (H.p H.C) +
      mark j (H.p H.B) * mark k (H.g H.b)) +
    (∑ l ∈ H.frame.s, move z l D i * H.frame.L l j * H.frame.R l k) = 0 := by
  let s : Sites n := ⟨D,H.B,H.C,hB,hC,H.bc,i,j,k⟩
  have hg (l) : base H.sample l D i = 0 := by rw [H.base_sample,hs];simp [mark,hi]
  have hm : move H.sample H.a D i = 0 := (H.move_sample ..).trans (hs _)
  have hz : ∑ l ∈ ordinary H.a H.b, s.simple H.sample z l =
      ∑ l ∈ H.frame.s, move z l D i * H.frame.L l j * H.frame.R l k := by
    refine sum_congr rfl ?_
    intro l hl
    simp only [s,Sites.simple,Sites.triple,H.amp hl,H.ord_B hl,H.ord_C hl,hg]
    ring
  have hu := s.response H.sep _ _ h
  rw [hz] at hu
  have hu' : s.simple H.sample z H.b = 0 := by simp [s,Sites.simple,H.amp_b,hg]
  rw [hu',zero_add] at hu
  have hb : base H.sample H.b H.B j = mark j (H.p H.B) := H.base_b _ _
  have hc : base H.sample H.b H.C k = mark k (H.p H.C) := H.base_b _ _
  simp only [s,Sites.mixed,Sites.triple,hg,hm,hb,hc,H.move_aB,H.move_aC] at hu
  linear_combination hu

theorem outside_zero (h : H.LineZero z) (D : Fin d) (hB : D ≠ H.B) (hC : D ≠ H.C)
    (i : Fin (n D)) (hi : i ≠ H.p D) (hs : ∀ l, H.profile l D i = 0)
    (l : Fin r) : move z l D i = 0 := by
  have htest := H.remainder z h D hB hC i hi hs
  have ho : H.f H.b ≠ H.p H.B := H.frame.op.symm
  have hz : H.g H.b ≠ H.p H.C := H.frame.zq.symm
  have hei (t) (ht : t ∈ H.frame.s) : move z t D i = 0 := by
    have he := htest (H.f t) (H.g t)
    have hs' : (∑ k ∈ H.frame.s, move z k D i * H.frame.L k (H.f t) * H.frame.R k (H.g t)) =
        move z t D i := by
      rw [sum_eq_single_of_mem t ht]
      · change move z t D i * H.frame.L t (H.frame.f t) * H.frame.R t (H.frame.g t) = _
        rw [H.frame.L_at ht,H.frame.R_at ht,mul_one,mul_one]
      · intro k _ hne
        have h0 : H.frame.L k (H.f t) = 0 := H.frame.L_else ht hne
        rw [h0,mul_zero,zero_mul]
    have hf : H.f t ≠ H.p H.B := H.frame.fo _ ht
    have hg : H.g t ≠ H.p H.C := H.frame.gz _ ht
    simpa [hs',mark,hf,hg] using he
  have hz' (j k) : (∑ t ∈ H.frame.s, move z t D i * H.frame.L t j * H.frame.R t k) = 0 := by
    refine sum_eq_zero fun t ht => ?_
    rw [hei t ht,zero_mul,zero_mul]
  by_cases ha : l = H.a
  · subst l
    simpa [hz',mark,ho.symm,hz.symm] using htest (H.p H.B) (H.p H.C)
  by_cases hb : l = H.b
  · subst l
    simpa [hz',mark,ho] using htest (H.f H.b) (H.p H.C)
  exact hei l (by simp [frame,ordinary,ha,hb])

theorem all_zero (h : H.LineZero z) (l : Fin r) (D : Fin d) (i : Fin (n D)) :
    move z l D i = 0 := by
  have hh := H.null_of_line z h
  obtain ⟨_,ha,hb,hx,hy,hu,hv⟩ := H.frame.center_zero (H.motion z) hh
  by_cases hp : i = H.p D
  · subst i; exact move_pivot ..
  by_cases hB : D = H.B
  · subst D
    by_cases e : l=H.a
    · subst l;exact hx _
    by_cases f : l=H.b
    · subst l;exact hu _
    exact (H.frame.ordinary_zero (H.motion z) hh (l:=l) (by simp [frame,ordinary,e,f])).2.2.1 i
  by_cases hC : D = H.C
  · subst D
    by_cases e : l=H.a
    · subst l;exact hy _
    by_cases f : l=H.b
    · subst l;exact hv _
    exact (H.frame.ordinary_zero (H.motion z) hh (l:=l) (by simp [frame,ordinary,e,f])).2.2.2 i
  by_cases hA : D = H.A
  · subst D
    by_cases hi : i = H.e
    · subst i
      by_cases e : l=H.a
      · subst l;exact ha
      by_cases f : l=H.b
      · subst l;exact hb
      obtain ⟨hz,hw,_⟩ := H.frame.ordinary_zero (H.motion z) hh
        (l:=l) (by simp [frame,ordinary,e,f])
      simp [motion] at hz hw
      simpa [hz] using hw
    apply H.outside_zero z h _ hB hC i hp _ l
    intro t
    unfold profile; split_ifs <;> simp [fill,H.ab,H.ac,mark,hi]
  apply H.outside_zero z h _ hB hC i hp _ l
  intro t
  unfold profile; split_ifs <;> simp [fill,hB,hC,hA]

theorem test : Test H.a H.b H.sample := by
  intro u ht he
  have h := H.null_of_line u he
  ext ⟨l,opt⟩
  cases opt with
  | none =>
    by_cases e : l=H.a
    · subst l; exact ht
    by_cases f : l=H.b
    · subst l; exact (H.frame.center_zero (H.motion u) h).1
    exact (H.frame.ordinary_zero (H.motion u) h (l:=l) (by simp [frame,ordinary,e,f])).1
  | some t =>
    obtain ⟨D,i,hi⟩ := t
    have hx := H.all_zero u he l D i
    change u ⟨l,some ⟨D,⟨i,hi⟩⟩⟩ = 0
    simpa only [move,hi,dite_false] using hx

end Layout
end Pair
end RankCompetition.TR05
