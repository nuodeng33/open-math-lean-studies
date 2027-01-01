import FermatWordGain

namespace FermatWord
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def row (V : I → J → ℤ) (h : I → ℤ) : J → ℤ :=
  fun j => ∑ i, h i * V i j

theorem ray_row (V : I → J → ℤ) (h : I → ℤ) (z : J → ℝ) :
    dot h (ray V z) = dot (row V h) z := by
  simp only [dot, ray, row, Int.cast_sum, Int.cast_mul, Finset.sum_mul,
     Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem chart_row (V : I → J → ℤ) (c : I → ℚ) (h : I → ℤ) (z : J → ℝ) :
    dot h (chart V c z) = dot h (origin c) + dot (row V h) z := by
  rw [chart,dot_add,ray_row]

theorem shifted {P : (I → ℝ) → ℝ} (hp : Waves (fun z => (P z : ℂ)))
    (V : I → J → ℤ) (S : Finset (J → ℝ)) :
    ∃ (T : Type) (_ : Fintype T) (a : T → ℂ) (h : T → I → ℤ),
      (∀ j, row V (h j) = 0 → a j = 0) ∧
      ∀ z, (gain P V S z : ℂ) = ∑ j, a j * phase (dot (h j) z) := by
  obtain ⟨T,_,a,h,ha⟩ := hp
  refine ⟨T,inferInstance,fun j => (∑ t ∈ S, a j * phase (dot (row V (h j)) t)) -
    S.card * a j,h,?_,?_⟩
  · intro j hj
    simp [hj,dot,phase_zero]
  · intro z
    simp only [gain, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_natCast, ha, dot_add, ray_row, phase_add]
    rw [Finset.sum_comm,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [sub_mul,Finset.sum_mul,mul_assoc]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    ring

def freq {d : ℕ} (a : I → ZMod d) (h : I → ℤ) : ℚ :=
  Rat.divInt (∑ i, h i * (a i).val) d

theorem freq_den {d : ℕ} (a : I → ZMod d) (h : I → ℤ) : (freq a h).den ∣ d :=
  Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)

theorem freq_dot {d : ℕ} (a : I → ZMod d) (h : I → ℤ) :
    ((freq a h : ℚ):ℝ) = dot h (point a) := by
  unfold freq
  rw [Rat.divInt_eq_div]
  push_cast
  simp only [dot,point,place,div_eq_mul_inv, Finset.sum_mul, mul_assoc]

theorem average {P : (I → ℝ) → ℝ} (V : I → J → ℤ) (S : Finset (J → ℝ))
    {T : Type} [Fintype T] (w : T → ℂ) (h : T → I → ℤ)
    (hw : ∀ z, (gain P V S z : ℂ) = ∑ j, w j * phase (dot (h j) z))
    {d : ℕ} (a : I → ZMod d) (D : ℕ) [NeZero D] :
    ((∑ u : (ZMod D)ˣ, gain P V S (times D (point a) u) : ℝ) : ℂ) =
    ∑ j, w j * ∑ u : (ZMod D)ˣ, phase ((u.val.val : ℝ) * freq a (h j)) := by
  simp only [Complex.ofReal_sum,hw,times,mult,dot_scale,← freq_dot,Finset.mul_sum]
  rw [Finset.sum_comm]


end
end FermatWord
