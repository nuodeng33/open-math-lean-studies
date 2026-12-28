module

public import StructureCompetition.BinaryMode.CubeProbe

/-! Bounding each Hamming star by the square of the spectral norm, up to a cubic remainder. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

private theorem small_triple {x y z δ : ℝ} (hx : |x|≤δ) (hy : |y|≤δ) (hz : |z|≤δ) :
    |x*y*z| ≤ δ^3 := by
  rw [abs_mul,abs_mul,show δ^3=δ*δ*δ by ring]
  have hd := (abs_nonneg _).trans hx
  gcongr

private theorem star_scalar {s a S δ : ℝ} (hd : 0≤δ) (h : δ≤1)
    (ha : 1-δ≤a) (hle : a≤s) (hup : s≤1+δ) (hs0 : 0≤S) (hc : S≤3*δ^2)
    (hp : a+S-5*δ^3 ≤ s*(1+S/2+2*δ^3)) :
    a^2+S ≤ s^2+25*δ^3 := by
  have hs : s*S ≤ S+3*δ^3 := by
    have ht := mul_le_mul_of_nonneg_left hc hd
    linarith only [ht,mul_le_mul_of_nonneg_right hup hs0]
  have hu : s*δ^3≤2*δ^3 :=
    mul_le_mul_of_nonneg_right (by linarith only [h,hup]) (pow_nonneg hd _)
  have he : S/2-11*δ^3≤s-a := by linarith only [hp,hs,hu,pow_nonneg hd 3]
  have hq : (S/2-11*δ^3)*(2-2*δ) ≤ (s-a)*(s+a) :=
    mul_le_mul he (by linarith only [ha,hle]) (by linarith only [h]) (sub_nonneg.mpr hle)
  linarith only [hq,mul_le_mul_of_nonneg_left hc hd,pow_nonneg hd 4]

theorem star_bound {T : Tensor 2 2} {δ : ℝ} (hd : 0≤δ) (h : δ≤1)
    (close : frobenius (T-diagonal)≤δ) {i j : Fin 2} (ne : i≠j) :
    starEnergy T i j ≤ spectral T^2+25*δ^3 := by
  have hup : spectral T ≤ 1+δ := by
    have ht := spectral_sub_bound (by decide) T diagonal
    rw [diagonal_spectral] at ht
    exact ht.trans (add_le_add_right close 1)
  have hb (u v w : Fin 2) (hne : ¬(u=v ∧ v=w)) : |entry T u v w|≤δ := by
    have e := (entry_dist T diagonal u v w).trans close
    rwa [diagonal_entry,ite_eq_right hne,sub_zero] at e
  have ha : 1-δ ≤ entry T i i i := by
    have e := (entry_dist T diagonal i i i).trans close
    rw [diagonal_entry,ite_eq_left ⟨rfl,rfl⟩] at e
    linarith only [(abs_le.mp e).1]
  let x := entry T j i i
  let y := entry T i j i
  let z := entry T i i j
  have hx : |x|≤δ := hb j i i (fun e => ne e.1.symm)
  have hy : |y|≤δ := hb i j i (fun e => ne e.1)
  have hz : |z|≤δ := hb i i j (fun e => ne e.2)
  have hbound (v : ℝ) (hv : |v|≤δ) : v^2≤δ^2 := sq_le_sq.mpr (hv.trans (le_abs_self _))
  have hc : x^2+y^2+z^2 ≤ 3*δ^2 := by
    linarith only [hbound x hx,hbound y hy,hbound z hz]
  refine star_scalar hd h ha ((le_abs_self _).trans (entry_bound T i i i)) hup
    (by positivity) hc ?_
  have q := cube_probe_bound T (leaning i j x) (leaning i j y) (leaning i j z)
  rw [cube_probe] at q
  have p := q.trans (mul_le_mul_of_nonneg_left (leaning_product ne hd h hx hy hz)
    (spectral_nonneg (by decide) T))
  have hb' : |entry T j j j|≤2 := (entry_bound T _ _ _).trans (by linarith only [h,hup])
  have hr : |x*y*z*entry T j j j| ≤ δ^3*2 := by
    rw [abs_mul]
    exact mul_le_mul (small_triple hx hy hz) hb' (abs_nonneg _) (pow_nonneg hd _)
  have h₁ := (abs_le.mp (small_triple hx hy (hb j j i (fun e => ne e.2.symm)))).1
  have h₂ := (abs_le.mp (small_triple hx hz (hb j i j (fun e => ne e.2)))).1
  have h₃ := (abs_le.mp (small_triple hy hz (hb i j j (fun e => ne e.1)))).1
  unfold x y z at *
  linarith only [p,h₁,h₂,h₃,(abs_le.mp hr).1]

end
end StructureCompetition.BinaryMode
