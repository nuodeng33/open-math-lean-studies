import MAISO4Primitive

/-! # Equality cases of the singular three-vector double-activation budget -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform
variable {x y z : ℝ}

theorem gram_gap (hx : 0 ≤ x) (h : x^2+y^2+z^2+2*x*y*z=1) :
    2*y*z ≤ 1-x := by
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 1+x)
  nlinarith only [h,sq_nonneg (y-z)]

set_option maxHeartbeats 800000 in
theorem face_rigidity (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x^2+y^2+z^2+2*x*y*z=1)
    (he : (2-x)*x^2+(2-y)*y^2+(2-z)*z^2 ≤ 1) :
    (x=1 ∧ y=0 ∧ z=0) ∨ (x=0 ∧ y=1 ∧ z=0) ∨ (x=0 ∧ y=0 ∧ z=1) := by
  have gx := gram_gap hx h
  have gy := gram_gap hy (show y^2+z^2+x^2+2*y*z*x=1 by linarith only [h])
  have gz := gram_gap hz (show z^2+x^2+y^2+2*z*x*y=1 by linarith only [h])
  have hx' : x ≤ 1 := by linarith [mul_nonneg hy hz]
  have hy' : y ≤ 1 := by linarith [mul_nonneg hz hx]
  have hz' : z ≤ 1 := by linarith [mul_nonneg hx hy]
  have hs : 2*x*y*z*(x+y+z) ≤ 2*x*y*z := by
    linarith only [h,he,mul_le_mul_of_nonneg_left gx (sq_nonneg x),
      mul_le_mul_of_nonneg_left gy (sq_nonneg y),mul_le_mul_of_nonneg_left gz (sq_nonneg z)]
  have hp : x*y*z = 0 := by
    have hn : 0 ≤ x*y*z := by positivity
    by_contra hne
    have hpos : 0 < x*y*z := hn.lt_of_ne (Ne.symm hne)
    have h1 : x+y+z ≤ 1 := by
      apply le_of_mul_le_mul_left _ (by linarith : 0 < 2*x*y*z)
      linarith only [hs]
    have ht : 0 < y*z := lt_of_le_of_ne (mul_nonneg hy hz) fun hh =>
      hne (by rw [mul_assoc,← hh,mul_zero])
    nlinarith only [h,mul_nonneg hx hz,ht,
      mul_le_mul_of_nonneg_left hz' (mul_nonneg hx hy),
      mul_self_le_mul_self (by positivity : 0 ≤ x+y+z) h1]
  have hall : x^2*(1-x) + y^2*(1-y) + z^2*(1-z) ≤ 0 := by linarith only [he,h,hp]
  have alt (a : ℝ) (_ha : 0 ≤ a) (he : a^2*(1-a) ≤ 0) : a = 0 ∨ 1 ≤ a := by
    by_cases ha' : a = 0
    · exact Or.inl ha'
    right
    by_contra! hl
    exact (mul_pos (sq_pos_of_ne_zero ha') (sub_pos.mpr hl)).not_ge he
  have ax := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx')
  have ay := mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hy')
  have az := mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hz')
  rcases alt x hx (by linarith only [hall,ay,az]) with e|e
  · rcases alt y hy (by linarith only [hall,ax,az]) with f|f
    · right;right;exact ⟨e,f,by rw [e,f] at h; nlinarith only [h,hz,sq_nonneg z]⟩
    · right;left;exact ⟨e,le_antisymm hy' f,by rw [e,le_antisymm hy' f] at h; apply sq_eq_zero_iff.mp; nlinarith only [h,sq_nonneg z]⟩
  · have : x = 1 := le_antisymm hx' e
    left
    rw [this] at h hp
    refine ⟨this,?_,?_⟩ <;> apply sq_eq_zero_iff.mp <;> nlinarith only [h,hp,sq_nonneg y,sq_nonneg z]

variable {W : W3}
theorem G_symm (W : W3) (i j : Fin 3) : G W i j = G W j i := by
  simp only [G, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem G_nonneg (W : W3) (i : Fin 3) : 0 ≤ G W i i := by
  simp only [G, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem G_det (W : W3) (i j k : Fin 3) :
    G W i i * G W j j * G W k k + 2*G W i j * G W j k * G W i k =
      G W i i * (G W j k)^2 + G W j j * (G W i k)^2 + G W k k * (G W i j)^2 := by
  simp only [G, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  ring

def Cluster (W : W3) : Prop :=
  ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ G W i j = -1 ∧ G W i k = 0 ∧ G W j k = 0

theorem G_bound (W : W3) (i j : Fin 3) :
    0 ≤ G W i i + 2*G W i j + G W j j := by
  simp only [G, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  linarith only [sq_nonneg (W 0 i+W 0 j),sq_nonneg (W 1 i+W 1 j)]

theorem G_face (hd : ∀ i, G W i i = 1) (hn : ∀ i j, i ≠ j → G W i j ≤ 0)
    (hv : V 1 (G W 0 1) 0 + V 1 (G W 0 2) 0 + V 1 (G W 1 2) 0 ≤ 1/6) :
    Cluster W := by
  have hb (i j : Fin 3) : -1 ≤ G W i j := by
    have hh := G_bound W i j
    rw [hd,hd] at hh
    linarith
  have ht := G_det W 0 1 2
  rw [hd,hd,hd] at ht
  have hx := hn 0 1 (by decide)
  have hy := hn 0 2 (by decide)
  have hz := hn 1 2 (by decide)
  rw [V_eq (hb _ _) hx,V_eq (hb _ _) hy,V_eq (hb _ _) hz] at hv
  have hc := face_rigidity (neg_nonneg.mpr hx) (neg_nonneg.mpr hy) (neg_nonneg.mpr hz)
    (by linarith only [ht]) (by linarith only [hv])
  rcases hc with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · refine ⟨0,1,2,by decide,by decide,by decide,?_,?_,?_⟩ <;> linarith only [a,b,c]
  · refine ⟨0,2,1,by decide,by decide,by decide,?_,?_,?_⟩ <;>
      linarith only [a,b,c,G_symm W 2 1]
  · refine ⟨1,2,0,by decide,by decide,by decide,?_,?_,?_⟩ <;>
      linarith only [a,b,c,G_symm W 2 0,G_symm W 1 0]

#print axioms G_face

end
end MAIS.O4.Endpoint
