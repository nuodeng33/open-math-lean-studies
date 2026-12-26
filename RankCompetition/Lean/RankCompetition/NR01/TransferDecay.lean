module

public import RankCompetition.NR01.TransferUniform
public import RankCompetition.NR01.TransferRadius

/-! Boundedness on the whole half-plane and quadratic decay on the
top and sides of growing rectangles. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset

namespace RankCompetition.NR01.Transfer

def Outward (M R : ℝ) (z : Pt) :=
  R = 1 ∨ M ≤ R ∧ (R ≤ |z.1| ∨ R ≤ z.2)

def Decay (f g : Field) (M K : ℝ) :=
  ∀ z : Pt, 0 < z.2 → ∀ R : ℝ, 0 < R → Outward M R z →
    |f z| * R^2 ≤ K ∧ |g z| * R^2 ≤ K

variable {z : Pt} {n : ℕ} {a b : Profile n} {R : ℝ}

lemma beam_decay (c : ℝ) {h : ℝ} (hc : |c| ≤ n) (ha : 0 < h) (ht : 0 < z.2)
    (hr : Outward (2*(n:ℝ)+2) R z) :
    h * (beam c).F z * R ≤ branch c h z := by
  rcases hr with h₀ | ⟨hm,h₁⟩
  · rw [h₀,mul_one]
    exact beam_le _ ha ht
  apply beam_far _ ha ht
  rcases h₁ with hx | hx
  · have hs := abs_le.mp (delta_near c z.1)
    have hs' := abs_le.mp hc
    have hd := abs_le.mp (le_rad (delta c z.1) z.2)
    rcases le_total 0 z.1 with h | h
    · rw [abs_of_nonneg h] at hx
      linarith
    rw [abs_of_nonpos h] at hx
    linarith
  · linarith [t_le_rad (delta c z.1) z.2]

lemma flux_bound {A B C U V W L R K : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : C ≤ A*B)
    (hr : 0 < R) (he : A*R ≤ L) (hf : B*R ≤ L)
    (hk : 0 < K) (hu : |U| ≤ K) (hv : |V| ≤ K) (hw : |W| ≤ K) :
    |A^2 * U + B^2 * V + C * W| * R^2 ≤ 3*L^2*K := by
  have he' := pow_le_pow_left₀ (mul_nonneg ha hr.le) he 2
  have hf' := pow_le_pow_left₀ (mul_nonneg hb hr.le) hf 2
  have g : C * R^2 ≤ L^2 :=
    calc
      _ ≤ A*B*R^2 := mul_le_mul_of_nonneg_right hd (sq_nonneg _)
      _ = (A*R)*(B*R) := by ring
      _ ≤ L^2 := by
        rw [sq]
        exact mul_le_mul he hf (mul_nonneg hb hr.le) ((mul_nonneg ha hr.le).trans he)
  have t : |A^2 * U + B^2 * V + C * W| ≤ A^2*K+B^2*K+C*K := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
    · rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg A),abs_of_nonneg (sq_nonneg B)]
      exact add_le_add (mul_le_mul_of_nonneg_left hu (sq_nonneg A))
        (mul_le_mul_of_nonneg_left hv (sq_nonneg B))
    · rw [abs_mul,abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left hw hc
  linarith only [mul_le_mul_of_nonneg_right t (sq_nonneg R),
    mul_le_mul_of_nonneg_right he' hk.le, mul_le_mul_of_nonneg_right hf' hk.le,
    mul_le_mul_of_nonneg_right g hk.le]

namespace Profile

def bounded (a : Profile n) := ∀ i, |a.center i| ≤ (n:ℝ)

lemma H_decay (a : Profile n) (ha : a.bounded) (s : Smoothing n)
    (ht : 0 < z.2) (hr : Outward (2*(n:ℝ)+2) R z) :
    a.H s z * R ≤ n*s.c := by
  have h (i) (hi : i ∈ a.idx) :
      a.ht i * (beam (a.center i)).F z * R ≤ s.c * a.cap s z :=
    (beam_decay _ (ha i) (a.positive i hi) ht hr).trans (a.cap_lower s ht hi)
  have e := Finset.sum_le_sum h
  rw [← sum_mul,sum_const,nsmul_eq_mul] at e
  have hc : a.idx.card ≤ n := by simpa using card_le_univ a.idx
  have hp := (a.cap_gauge s ht).pos
  unfold H Wave.quotient wave mix
  dsimp only
  rw [div_mul_eq_mul_div,div_le_iff₀ hp,mul_assoc]
  exact e.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (mul_pos s.pos hp).le)

lemma decay (h : a.admissible b) (ha : a.bounded) (hb : b.bounded) (s : Smoothing n) :
    ∃ K : ℝ, 0 ≤ K ∧ Decay (a.X b s) (a.T b s) (2*n+2) K := by
  obtain ⟨K,hK,hk⟩ := uniform
  refine ⟨3*(n*s.c)^2*K,by positivity,?_⟩
  intro z ht R hr he
  have u := a.solves ht
  have v := b.solves ht
  have hu := hk _ u.in_box
  have hv := hk _ v.in_box
  have hw := hk _ (Wave.mixed_box u v)
  rw [← u.lx_eq, ← u.lt_eq] at hu
  rw [← v.lx_eq, ← v.lt_eq] at hv
  constructor
  · exact flux_bound (a.H_pos s ht).le (b.H_pos s ht).le (cross_pos _ _ ht).le
      (cross_le h s ht) hr (a.H_decay ha s ht he) (b.H_decay hb s ht he) hK hu.1 hv.1 hw.2.2.1
  · exact flux_bound (a.H_pos s ht).le (b.H_pos s ht).le (cross_pos _ _ ht).le
      (cross_le h s ht) hr (a.H_decay ha s ht he) (b.H_decay hb s ht he) hK
      hu.2.1 hv.2.1 hw.2.2.2

end Profile

end RankCompetition.NR01.Transfer
