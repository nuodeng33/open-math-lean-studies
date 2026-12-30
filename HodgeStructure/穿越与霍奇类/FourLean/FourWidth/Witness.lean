import FourWidth.Powers

namespace FourWidth

variable {R : Type*} [CommRing R] {X Y W : R}

theorem kill_power {x y : R} (hxy : x*y = 0) {i : ℕ} (hi : 0 < i) (j : ℕ) :
    x^i * y^(j+1) = 0 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [hk,pow_succ,pow_succ,show x^k*x*(y^j*y)=(x^k*y^j)*(x*y) by ring,hxy,mul_zero]

theorem kill {x y : R} (hxy : x*y = 0) {i : ℕ} (hi : 0 < i) : x^i*y = 0 := by
  simpa only [zero_add,pow_one] using kill_power hxy hi 0

theorem first_mul (hXY : X * Y = 0) (hXW : X * W = 0)
    (n : ℕ) {i : ℕ} (hi : 0 < i) :
    X^i * sample X Y W n ⟨0, Nat.succ_pos _⟩ = X^(i+1) := by
  simp only [sample,mul_add,kill_power hXY hi,kill hXW hi,
    zero_add,pow_one,add_zero]
  rw [pow_succ]

theorem last_mul (hXY : X * Y = 0) (hYW : Y * W = 0)
    (n : ℕ) {i : ℕ} (hi : 0 < i) :
    Y^i * sample X Y W n ⟨n, Nat.lt_succ_self _⟩ = Y^(i+1) := by
  have hYX : Y * X = 0 := by rw [mul_comm,hXY]
  simp only [sample,mul_add,kill_power hYX hi,kill hYW hi,
    Nat.sub_self,zero_add,pow_one,add_zero]
  rw [pow_succ]

theorem dual_anchor (hXY : X * Y = 0) (hXW : X * W = 0) (hYW : Y * W = 0)
    {n : ℕ} (b c : Fin (n+1))
    (hb : 0 < b.val) (hc : c.val < n) (hbc : b < c) :
    sample X Y W n b - sample X Y W n c =
        (X^b.val-X^c.val) * sample X Y W n ⟨0,Nat.succ_pos _⟩ +
        (Y^(n-b.val)-Y^(n-c.val)) * sample X Y W n ⟨n,Nat.lt_succ_self _⟩ := by
  change b.val < c.val at hbc
  rw [sub_mul,sub_mul,first_mul hXY hXW _ hb, first_mul hXY hXW _ (by omega),
    last_mul hXY hYW _ (by omega),last_mul hXY hYW _ (by omega),sample,sample]
  ring

def middle {n : ℕ} (j : Fin n) : Fin (n+2+1) := ⟨j.val+1,by omega⟩

theorem coordinate (hXY : X * Y = 0) (hXW : X * W = 0) (hYW : Y * W = 0)
    {n : ℕ} (j : Fin n) :
    ∃ t, Eval (sample X Y W (n+2)) t = 0 ∧ t ∈ Generated (sample X Y W (n+2)) 4 ∧
      ∀ i : Fin n, t (middle i) = if j = i then 1 else 0 := by
  let a : Fin (n+2+1) := ⟨0,by omega⟩
  let c : Fin (n+2+1) := ⟨n+1,by omega⟩
  let d : Fin (n+2+1) := ⟨n+2,by omega⟩
  have h1 : a < middle j := by change (0 : ℕ) < j.val+1; omega
  have h2 : middle j < c := by simp [c,middle]
  have h3 : c < d := by simp [c,d]
  obtain ⟨t,ht,hb,hs,hg⟩ := four h1 h2 h3
    (dual_anchor hXY hXW hYW (middle j) c (by simp [middle]) (by simp [c]) h2)
  refine ⟨t,ht,hg,?_⟩
  intro i
  by_cases h : j = i
  · subst j
    simp [hb]
  rw [ite_eq_right h]
  apply hs
  simp only [Finset.mem_insert,Finset.mem_singleton]
  simp only [a,c,d,middle,Fin.mk.injEq]
  omega

end FourWidth
