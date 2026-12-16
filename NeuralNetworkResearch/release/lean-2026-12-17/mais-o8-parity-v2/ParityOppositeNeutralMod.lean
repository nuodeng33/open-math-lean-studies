import ParityOppositePairClose

/-! Exact tie norm imbalance in the original integer weights.
Retain the full odd base 308947, not just its factor 1361. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Mixed Finset Real
open MAIS.CoinLine.Parity.Original
attribute [local irreducible] live
set_option maxRecDepth 4096

theorem equal_size_normal_cancel {M : Finset Site} {t : Site} (ht : t ∉ M)
    (hn : size (gradient0 M)=size (gradient0 (insert t M))) :
    normal M t+normal (insert t M) t=0 := by
  have hk : coeff0 t≠0 := by
    unfold coeff0
    have hp := weight_pos input.2.2.1 input.2.2.2.1.le t
    have hl : label t≠0 := by intro h; simpa [h] using abs_label t
    exact mul_ne_zero (by positivity) hl
  rw [←dot_grad,←dot_grad]
  have he :
      size (gradient0 (insert t M))-size (gradient0 M) =
        coeff0 t*(dot (gradient0 M) (headVec t)+dot (gradient0 (insert t M)) (headVec t)) := by
    rw [insert_grad ht]
    simp only [size,dot,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [←hn,sub_self] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hk

def normalScale : ℝ := eps/(827:ℝ)^2/308947/2

theorem normalScale_pos : 0<normalScale := by unfold normalScale eps; norm_num

theorem normal_int_expansion (M : Finset Site) (t : Site) :
    normal M t = normalScale*
      (↑(308947*(∑ i ∈ M, cellZ t i)+
             762055129*(∑ i ∈ M.filter (fun i => c i=L),cellZ t i)) : ℝ) := by
  unfold normal
  rw [Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_sum,Int.cast_sum]
  rw [sum_filter, mul_sum, mul_sum, ←sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [base_weight,←label_eq]
  unfold normalScale cellZ dotZ ip x
  push_cast
  split <;> ring

theorem normal_entry_int (t : Site) :
    weight eps t/2*label t*ip (x t) (x t)=
      normalScale*(↑((308947+if c t=L then (762055129:ℤ) else 0)*cellZ t t) : ℝ) := by
  rw [base_weight,←label_eq]
  unfold normalScale cellZ dotZ ip x
  push_cast
  split <;> ring

theorem equal_size_integer_identity {M : Finset Site} {t : Site}
    (ht : t ∉ M) (hn : size (gradient0 M)=size (gradient0 (insert t M))) :
    308947*(2*(∑ i ∈ M,cellZ t i)+cellZ t t)+
      762055129*(2*(∑ i ∈ M.filter (fun i => c i=L),cellZ t i)+
        (if c t=L then cellZ t t else 0))=0 := by
  have he := equal_size_normal_cancel ht hn
  have H := (show normal (insert t M) t=normal M t+
      weight eps t/2*label t*ip (x t) (x t) by unfold normal;rw [sum_insert ht,add_comm])
  rw [H,normal_int_expansion,normal_entry_int] at he
  have he' : normalScale*
      (↑(308947*(2*(∑ i ∈ M,cellZ t i)+cellZ t t)+
        762055129*(2*(∑ i ∈ M.filter (fun i => c i=L),cellZ t i)+
          (if c t=L then cellZ t t else 0))) : ℝ)=0 := by
    split_ifs at he ⊢ <;> push_cast at he ⊢ <;> linear_combination he
  have he0 := (mul_eq_zero.mp he').resolve_left normalScale_pos.ne'
  exact_mod_cast he0

theorem dvd_top_of_equal_size {M : Finset Site} {t : Site}
    (ht : t ∉ M) (hn : size (gradient0 M)=size (gradient0 (insert t M))) :
    (308947:ℤ) ∣ 2*(∑ i ∈ M.filter (fun i => c i=L),cellZ t i)+
        (if c t=L then cellZ t t else 0) := by
  let B : ℤ := 308947
  let C : ℤ := 762055129
  let u : ℤ := 2*(∑ i ∈ M,cellZ t i)+cellZ t t
  let v : ℤ := 2*(∑ i ∈ M.filter (fun i => c i=L),cellZ t i)+
        (if c t=L then cellZ t t else 0)
  have h : B*u+C*v=0 := equal_size_integer_identity ht hn
  change B∣v
  refine ⟨67627*u+166810172*v,?_⟩
  have hb : 67627*C-166810172*B=-1 := by norm_num [B,C]
  linear_combination -67627*h+v*hb

private theorem even_of_weighted_even (u v w : ℤ)
    (h : 308947*(2*u+w)+762055129*(2*v)=0) : w%2=0 := by
  have hd : (2:ℤ)∣308947*w := ⟨-(308947*u+762055129*v),by linear_combination h⟩
  have hp : Prime (2:ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  exact Int.emod_eq_zero_of_dvd ((hp.dvd_mul.mp hd).resolve_left (by norm_num))

private theorem odd_sum_of_square_even (p c : ℤ)
    (h : (1+p*p+c*c)%2=0) : (p+c)%2=1 := by
  have hp : p%2=0 ∨ p%2=1 := by omega
  have hc : c%2=0 ∨ c%2=1 := by omega
  rw [Int.add_emod (1+p*p),Int.add_emod 1,Int.mul_emod p p,Int.mul_emod c c] at h
  rw [Int.add_emod]
  rcases hp with hp|hp <;> rcases hc with hc|hc <;> simp [hp,hc] at h ⊢

/-- The off-top tied feature must have odd sum of the two integer coordinates. -/
theorem off_top_opposite_parity_of_equal_size {M : Finset Site} {t : Site}
    (ht : t ∉ M) (hT : c t≠L) (hn : size (gradient0 M)=size (gradient0 (insert t M))) :
    (p t+c t)%2=1 := by
  have h := equal_size_integer_identity ht hn
  rw [if_neg hT,add_zero] at h
  have he := even_of_weighted_even _ _ _ h
  have hN : ((1:ℤ)+(p t:ℤ)*(p t:ℤ)+(c t:ℤ)*(c t:ℤ))%2=0 := by
    unfold cellZ dotZ labelZ at he
    split at he
    · simpa only [one_mul] using he
    · rw [neg_one_mul] at he
      exact (Int.emod_eq_zero_of_dvd (Int.dvd_neg.mp (Int.dvd_of_emod_eq_zero he)))
  exact_mod_cast odd_sum_of_square_even _ _ hN

#print axioms equal_size_integer_identity
#print axioms dvd_top_of_equal_size
#print axioms off_top_opposite_parity_of_equal_size
end MAIS.CoinLine.Parity.SingleTail
