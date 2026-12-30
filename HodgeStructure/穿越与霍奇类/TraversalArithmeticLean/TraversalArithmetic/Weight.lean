import TraversalArithmetic.Odd

namespace TraversalArithmetic
open Finset

variable {I : Type*} [Fintype I]

def normSum (x : I → ℤ) : ℤ := ∑ i, |x i|

def reading (x c : I → ℤ) : ℤ := ∑ i, x i * c i

theorem bit_lift (u : ℤ) : (↑u : Bit) = 0 ↔ u%2=0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact Int.dvd_iff_emod_eq_zero

theorem even4 (x c : ℤ) (hx : x%2=0) (hc : c%2=1) : 4 ∣ x*c-|x| := by
  obtain ⟨a,ha⟩ : ∃ a, x = 2*a := ⟨x/2,by omega⟩
  obtain ⟨b,hb⟩ : ∃ b, c = 2*b+1 := ⟨c/2,by omega⟩
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h, ha, hb]
    exact ⟨a*b, by ring⟩
  · rw [abs_of_neg (by omega : x<0), ha,hb]
    exact ⟨a*b+a, by ring⟩

theorem norm_four {x c : I → ℤ} (hx : ∀ i, x i%2=0) (hc : ∀ i, c i%2=1) :
    4 ∣ reading x c - normSum x := by
  unfold reading normSum
  rw [← sum_sub_distrib]
  exact Finset.dvd_sum (fun i _ => even4 _ _ (hx i) (hc i))

theorem read_bound {x c : I → ℤ} {m : ℤ}
    (hc : ∀ i, |c i|<m) (hx : ∃ i, x i ≠ 0) :
    |reading x c| < normSum x * m := by
  unfold reading normSum
  rw [sum_mul]
  refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) ?_
  apply sum_lt_sum
  · intro i _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hc i).le (abs_nonneg _)
  obtain ⟨i,hi⟩ := hx
  exact ⟨i,mem_univ _,by rw [abs_mul]; exact mul_lt_mul_of_pos_left (hc i) (abs_pos.mpr hi)⟩

theorem norm_nonnegative (x : I → ℤ) : 0 ≤ normSum x := sum_nonneg (fun _ _ => abs_nonneg _)

theorem weighted_zero {x c : I → ℤ} {m v : ℤ}
    (hm : 0 < m) (hc : ∀ i, |c i|<m) (hw : ∀ i, c i%2=1)
    (hx : ∀ i, x i%2=0) (hs : normSum x < 8)
    (hr : reading x c = 2*m*v) (hv : v%2=0) : v = 0 := by
  by_contra h
  have hz : ∃ i, x i ≠ 0 := by
    by_contra! he
    simp [reading,he,hm.ne',h] at hr
  have h1 := norm_four hx hw
  have h2 : 4 ∣ reading x c := by
    rw [hr,show v=2*(v/2) by omega]
    exact ⟨m*(v/2), by ring⟩
  have h3 : normSum x ≤ 4 := by omega
  have h4 := read_bound hc hz
  rw [hr,abs_mul,abs_of_pos (by omega : 0 < 2*m)] at h4
  have h5 : 2 ≤ |v| := by rw [abs_eq_max_neg]; omega
  nlinarith

theorem odd_weighted_zero {x c : I → ℤ} {m v : ℤ}
    (hm : 0 < m) (ho : m%2=1) (hc : ∀ i, |c i|<m) (hw : ∀ i, c i%2=1)
    (hx : ∀ i, x i%2=0) (hs : normSum x ≤ 4)
    (hr : reading x c = 2*m*v) : v=0 := by
  by_cases h : v%2=0
  · exact weighted_zero hm hc hw hx (by omega) hr h
  have hz : ∃ i, x i ≠ 0 := by
    by_contra! he
    have hv : v ≠ 0 := by omega
    simp [reading,he,hm.ne',hv] at hr
  have h1 := norm_four hx hw
  have h2 : 4 ∣ reading x c - 2 := by
    rw [hr,show m=2*(m/2)+1 by omega,show v=2*(v/2)+1 by omega]
    exact ⟨2*(m/2)*(v/2)+m/2+v/2,by ring⟩
  have h3 : normSum x ≤ 2 := by omega
  have h4 := read_bound hc hz
  rw [hr,abs_mul,abs_of_pos (by omega : 0 < 2*m)] at h4
  have h5 : 1 ≤ |v| := by rw [abs_eq_max_neg]; omega
  nlinarith

theorem add_norm (x y : I → ℤ) : normSum (x+y) ≤ normSum x + normSum y := by
  unfold normSum
  rw [← sum_add_distrib]
  exact sum_le_sum (fun i _ => abs_add_le _ _)

theorem save_one {x y : I → ℤ} (hx : normSum x ≤ 4) (hy : normSum y ≤ 4)
    {i : I} (px : x i ≠ 0) (py : y i ≠ 0) :
    normSum (x+y)<8 ∨ normSum (x-y)<8 := by
  have h : (∑ i, (|x i| + |y i|)) ≤ 8 := by
    rw [sum_add_distrib]
    exact add_le_add hx hy
  have h₀ : |x i + y i| < |x i| + |y i| ∨ |x i-y i| < |x i| + |y i| := by
    simp only [abs_eq_max_neg]
    omega
  rcases h₀ with ha | hb
  · exact Or.inl ((sum_lt_sum (f:=fun j => |(x+y) j|) (fun j _ => abs_add_le (x j) (y j))
      ⟨i,mem_univ _,ha⟩).trans_le h)
  · exact Or.inr ((sum_lt_sum (f:=fun j => |(x-y) j|) (fun j _ => abs_sub (x j) (y j))
      ⟨i,mem_univ _,hb⟩).trans_le h)

theorem read_add (x y c : I → ℤ) : reading (x+y) c = reading x c + reading y c := by
  simp only [reading,Pi.add_apply,add_mul,sum_add_distrib]

theorem read_sub (x y c : I → ℤ) : reading (x-y) c = reading x c - reading y c := by
  simp only [reading,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem recover_common {T : Type*} {m : ℤ} {x y : I → ℤ} {c : T → I → ℤ} {f g : T → ℤ}
    (hm : 0<m) (hc : ∀ t i, |c t i|<m) (hw : ∀ t i, c t i%2=1)
    (hx : normSum x ≤ 4) (hy : normSum y ≤ 4)
    (hf : ∀ t, reading x (c t) = 2*m*f t) (hg : ∀ t, reading y (c t) = 2*m*g t)
    (he : ∀ t, |f t|=|g t|) (ht : ∀ i, (x i+y i)%2=0) (hz : ∃ i, x i%2≠0) :
    f=g ∨ f= -g := by
  obtain ⟨i,hi⟩ := hz
  have hh := ht i
  rcases save_one hx hy (i:=i) (by omega) (by omega) with hp | hm'
  · right
    funext t
    have h₀ := he t
    have h₁ : reading (x+y) (c t) = 2*m*(f t+g t) := by rw [read_add,hf,hg];ring
    exact eq_neg_of_add_eq_zero_left (weighted_zero hm (hc t) (hw t) ht hp h₁ (by rcases abs_eq_abs.mp h₀ with t | t <;> omega))
  · left
    funext t
    have h₀ := he t
    have h₁ : reading (x-y) (c t) = 2*m*(f t-g t) := by rw [read_sub,hf,hg];ring
    exact sub_eq_zero.mp (weighted_zero hm (hc t) (hw t)
      (fun j => by have hj := ht j; rw [Pi.sub_apply]; omega) hm' h₁ (by rcases abs_eq_abs.mp h₀ with t | t <;> omega))

end TraversalArithmetic
