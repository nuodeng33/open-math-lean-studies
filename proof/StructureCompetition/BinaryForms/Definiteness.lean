module

public import StructureCompetition.BinaryForms.Directional

/-! Testing signed decompositions by iterated directions and the positivity of even powers. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d n : ℕ} {S : Finset ℝ} {a : ℝ → ℝ} {b c : ℝ}

theorem sin_ne_of_chart {s t : ℝ} (hs : s∈Ioc b (b+π)) (ht : t∈Ioc b (b+π))
    (hne : s≠t) : sin (t-s)≠0 := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact (sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) (by linarith only [hs.1,ht.2])).ne'
  exact (sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr h) (by linarith only [ht.1,hs.2])).ne

theorem span_plane (h : 1<S.card) (hs : ∀ x∈S, x∈Ioc b (b+π)) (t : ℝ) :
    ∃ x∈S, cos (t-x)≠0 := by
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp h
  by_contra! he
  apply sin_ne_of_chart (hs _ hx) (hs _ hy) ne
  rw [show y-x=(t-x)-(t-y) by ring,sin_sub,he y hy,he x hx,mul_zero,zero_mul,sub_zero]

theorem even_definite (h : 1<S.card) (hs : ∀ x∈S, x∈Ioc b (b+π))
    (he : Even d) (ha : ∀ x∈S, 0<c*a x) (t : ℝ) :
    0<c*traceForm d (mixture d S a) t := by
  obtain ⟨x,hx,ne⟩ := span_plane h hs t
  rw [mixture_value,Finset.mul_sum]
  simp only [←mul_assoc]
  exact Finset.sum_pos' (fun y hy => mul_nonneg (ha y hy).le (he.pow_nonneg _))
    ⟨x,hx,mul_pos (ha _ hx) (he.pow_pos ne)⟩

def sineProduct (l : List ℝ) (x : ℝ) := (l.map (fun q => sin (x-q))).prod

theorem sineProduct_cons (l : List ℝ) (q x : ℝ) :
    sineProduct (q::l) x=sin (x-q)*sineProduct l x := by simp [sineProduct]

theorem RootMass.test (hm : RootMass (traceForm d (mixture d S a)) n)
    (h : 1<S.card) (hs : ∀ x∈S, x∈Ioc b (b+π)) {l : List ℝ} (hl : l.length≤d)
    (he : Even (d-l.length)) (ha : ∀ x∈S, 0<c*a x*sineProduct l x) :
    n≤l.length := by
  induction l generalizing n d a with
  | nil =>
    by_contra! hn
    obtain ⟨t,ht⟩ := hm.root hn
    have hp := even_definite h hs (show Even d by simpa using he) (a := a) (c := c)
      (by simpa [sineProduct] using ha) t
    rw [ht,mul_zero] at hp
    exact lt_irrefl _ hp
  | cons q l ih =>
    rw [List.length_cons] at hl he ⊢
    cases d with
    | zero => omega
    | succ d =>
      have hv := hm.sweep (mixture_form _ _ _) q
      rw [sweep_mixture] at hv
      rw [Nat.succ_sub_succ_eq_sub] at he
      have hu (x) (hx : x∈S) : 0<c*incline (d+1) q a x*sineProduct l x := by
        have hh := ha x hx
        rw [sineProduct_cons] at hh
        rw [incline]
        linarith only [mul_pos (by positivity : 0<(↑(d+1) : ℝ)) hh]
      have hh := ih hv (by omega) he hu
      omega

end
end StructureCompetition.BinaryForms
