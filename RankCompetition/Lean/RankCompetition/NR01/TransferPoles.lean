module

public import RankCompetition.NR01.TransferResponseBound

/-! The zero-height responses imply both polar responses by
adding their fixed-space and negative-space components. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped Classical InnerProductSpace

namespace RankCompetition.NR01.Transfer.Feedback
open RankCompetition.NR01.Odd Odd.Gon

variable {n r : ℕ} {R : Mirror r}

lemma root_sum (hn : 3 ≤ n) : ∑ i : Fin n, root i = 0 := by
  let t := Complex.exp (2 * (π : ℂ) * Complex.I / n)
  have ht : IsPrimitiveRoot t n := Complex.isPrimitiveRoot_exp n (by omega)
  have he : ∑ i : Fin n, root i = ∑ i ∈ range n, t^i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ => root_power i
  rw [he]
  have hne : t ≠ 1 := by
    intro h
    have hh := ht.pow_inj (show 1 < n by omega) (show 0 < n by omega)
      (by rw [pow_one,h,pow_zero])
    omega
  apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
  rw [geom_sum_mul,ht.pow_eq_one,sub_self,zero_mul]

lemma sum_pack (f : Fin n → Fin r → ℝ) (m u v : Fin n → ℝ) :
    ∑ i, pack (f i) (m i) (u i) (v i) =
      pack (∑ i, f i) (∑ i, m i) (∑ i, u i) (∑ i, v i) := by
  ext i
  cases i with
  | inl i => simp [Finset.sum_apply]
  | inr i => fin_cases i <;> simp

lemma Vertices.poles (hr : Vertices R n) (hn : 3 ≤ n) :
    Out R 1 1 0 0 ∧ Out R 1 (-1) 0 0 := by
  unfold Vertices Out at hr
  choose x hx using hr
  have h₁ : ∑ i : Fin n, 2*cos (ray i) = 0 := by
    have he := congrArg Complex.re (root_sum hn)
    rw [← mul_sum]
    simp only [Complex.re_sum,root_re,Complex.zero_re] at he
    rw [he,mul_zero]
  have h₂ : ∑ i : Fin n, 2*sin (ray i) = 0 := by
    have he := congrArg Complex.im (root_sum hn)
    rw [← mul_sum]
    simp only [Complex.im_sum,root_im,Complex.zero_im] at he
    rw [he,mul_zero]
  let y := ∑ i, x i
  let z := ∑ i, fun k => |x i k|
  let m : ℝ := n * 2
  have hm : 0 < m := by
    unfold m
    have hp : 0 < n := by omega
    positivity
  have he : R.map (pack y m 0 0) = pack z 0 0 0 := by
    unfold Responds at hx
    have hh := sum_congr (s₁ := univ) rfl (fun i _ => hx i)
    rw [← map_sum,sum_pack,sum_pack,h₁,h₂] at hh
    simpa [y,z,m] using hh
  have alt : R.map (pack z 0 0 0) = pack y m 0 0 := by rw [← he,R.twice]
  have hab : (fun k => |(y+z) k|) = y+z := by
    funext k
    apply abs_of_nonneg
    simp only [y,z,Pi.add_apply,Finset.sum_apply,← sum_add_distrib]
    exact sum_nonneg fun i _ => by linarith [neg_le_abs (x i k)]
  have hba : (fun k => |(y-z) k|) = z-y := by
    funext k
    rw [Pi.sub_apply,Pi.sub_apply,abs_of_nonpos,neg_sub]
    simp only [y,z,Finset.sum_apply,← sum_sub_distrib]
    exact sum_nonpos fun i _ => sub_nonpos.mpr (le_abs_self _)
  have hu : Out R m m 0 0 := by
    refine ⟨y+z,?_⟩
    rw [Responds,hab]
    have hh := congrArg R.map (pack_sum y z m 0 0 0 0 0)
    rw [map_add,he,alt,pack_sum,add_comm z y] at hh
    simpa using hh.symm
  have hv : Out R m (-m) 0 0 := by
    refine ⟨y-z,?_⟩
    rw [Responds,hba]
    have hh := congrArg R.map (pack_sub y z m 0 0 0 0 0)
    rw [map_sub,he,alt,pack_sub] at hh
    simpa using hh.symm
  exact ⟨by simpa [hm.ne'] using hu.scale (inv_pos.mpr hm).le,
    by simpa [hm.ne'] using hv.scale (inv_pos.mpr hm).le⟩

end RankCompetition.NR01.Transfer.Feedback
