import ParityGeneralShape
/-! # Arithmetic of a rising finite separator shape -/
noncomputable section
namespace MAIS.CoinLine.ParityGeneral
open Mixed Finset Filter Real Set
open scoped Topology
open Parity (State a u sep dominated_increment convergence_of_increment sign_persistence)

variable {L : ℕ} {ε : ℝ}


def disk {L : ℕ} (i : Datum L) := ((c i:ℝ)-p i)

theorem hyp_triangle (L : ℕ) (j k : ℕ) (hL : 8 ≤ L) (hj : j < L-ceiling L) (hk : k < 2*j+1) :
    ∃! i : Datum L, p i = ceiling L+j+1 ∧ c i = k+1 := by
  apply encoding_bijective _ _ <;> have := half_bounds L <;> omega

noncomputable def triangle (L j k : ℕ) (hL : 8 ≤ L) (hj : j < L-ceiling L) (hk : k < 2*j+1) :
    Datum L := Classical.choose (hyp_triangle L j k hL hj hk)

theorem triangle_spec (L j k : ℕ) (hL : 8 ≤ L) (hj : j < L-ceiling L) (hk : k < 2*j+1) :
    p (triangle L j k hL hj hk) = ceiling L+j+1 ∧ c (triangle L j k hL hj hk) = k+1 :=
  (Classical.choose_spec (hyp_triangle L j k hL hj hk)).1

def ndiss (L : ℕ) (ε : ℝ) (U : Hidden) :=
  ∑ i ∈ live L U, weight ε i/2*label i*disk i

theorem ndiss_nonneg (hp : Epsilon ε) (i : Datum L) :
    0 ≤ weight ε i / 2 * label i * disk i := by
  unfold disk label
  have hh := weight_pos hp.1 hp.2 i
  split
  · rename_i hi
    rw [mul_one]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hi.le))
  · rename_i hi
    have he := lt_of_le_of_ne (not_lt.mp hi) (encoded i).2.2.2.1.symm
    rw [mul_neg_one]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr (by exact_mod_cast he.le))

theorem tri_lower (hp : Epsilon ε) (hL : 8 ≤ L) {l : ℝ} (hl : -1/2 < l)
    {U : Hidden} (hs : widthShape L U l) (hb : 0 < U.2.1) :
    minWeight L ε/2*(hR L)*((L-ceiling L : ℕ):ℝ)^2 ≤ ndiss L ε U := by
  classical
  let n := L-ceiling L
  let ι := Sigma (fun j : Fin n => Fin (2*(j:ℕ)+1))
  let φ : ι → Datum L := fun z => triangle L z.1 z.2 hL z.1.isLt z.2.isLt
  have hφ (z : ι) : p (φ z) = ceiling L+(z.1:ℕ)+1 ∧ c (φ z) = z.2.val+1 :=
    triangle_spec _ _ _ _ _ _
  have hh (z : ι) : c (φ z) < p (φ z) := by
    rw [(hφ z).1,(hφ z).2]
    have h := (half_bounds L).2.1
    have he := z.1.isLt
    have hf := z.2.isLt
    unfold n at he
    omega
  have hi : Function.Injective φ := by
    rintro ⟨j,k⟩ ⟨j',k'⟩ e
    have hp := congrArg p e
    have hq := congrArg c e
    rw [(hφ ⟨j,k⟩).1,(hφ ⟨j',k'⟩).1] at hp
    have hj : j=j' := Fin.ext (by change ceiling L+j.val+1=ceiling L+j'.val+1 at hp;omega)
    subst j'
    rw [(hφ ⟨j,k⟩).2,(hφ ⟨j,k'⟩).2] at hq
    have hk : k=k' := Fin.ext (by change k.val+1=k'.val+1 at hq;omega)
    subst k'
    rfl
  have hlive (z : ι) : φ z ∈ live L U := by
    apply mem_live.mpr
    rw [shape_gate hs]
    apply mul_pos hb
    rw [(hφ z).1,(hφ z).2]
    have hkc : (z.2.val:ℝ)+1 ≤ 2*z.1.val+1 := by
      exact_mod_cast (Nat.succ_le_of_lt z.2.isLt)
    push_cast
    nlinarith only [mul_lt_mul_of_pos_right hl (show 0 < (z.2.val:ℝ)+1 by positivity),hkc]
  let vf : Datum L → ℝ := fun i => weight ε i/2*label i*disk i
  have hs' : ∑ z : ι, vf (φ z) ≤ ndiss L ε U := calc
    _ = ∑ i ∈ univ.image φ, vf i := (sum_image hi.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (by rintro i hi; obtain ⟨z,_,rfl⟩ := mem_image.mp hi;exact hlive z)
      (fun i _ _ => ndiss_nonneg hp i)
  have hv (z : ι) : vf (φ z) =
      minWeight L ε/2*(hR L+(z.1:ℝ)-(z.2.val:ℝ)) := by
    have hi := hh z
    unfold vf disk label
    rw [negative_plain hi,if_neg hi.not_gt,(hφ z).1,(hφ z).2]
    push_cast
    ring
  simp only [hv,←mul_sum] at hs'
  rw [Fintype.sum_sigma] at hs'
  have aux (j : Fin n) : (∑ k : Fin (2*(j:ℕ)+1), (hR L+(j:ℝ)-(k:ℝ))) =
      (2*(j:ℝ)+1)*hR L := by
    rw [sum_sub_distrib,Fin.sum_univ_eq_sum_range]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hh : (∑ k ∈ range (2*(j:ℕ)+1), (k:ℝ)) = ((2*(j:ℕ)+1:ℕ):ℝ)*(j:ℝ) := by
      rw [←Nat.cast_sum,←Nat.cast_mul]
      apply congrArg (fun x : ℕ => (x:ℝ))
      have hh : (∑ i ∈ range (2*j.val+1), i) * 2 = ((2*j.val+1)*j.val)*2 := by
        rw [Finset.sum_range_id_mul_two,Nat.add_sub_cancel]
        ring
      exact Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2) hh
    rw [hh]
    push_cast
    ring
  simp only [aux,←sum_mul] at hs'
  have hr : (∑ i : Fin n, (2*(i:ℝ)+1)) = (n:ℝ)^2 := by
    have he : ∀ n : ℕ, (∑ i ∈ range n, (2*(i:ℝ)+1)) = (n:ℝ)^2 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [sum_range_succ,ih]; push_cast;ring
    exact (Fin.sum_univ_eq_sum_range (fun j : ℕ => 2*(j:ℝ)+1) n).trans (he n)
  rw [hr] at hs'
  linarith only [hs']

#print axioms tri_lower


end MAIS.CoinLine.ParityGeneral
