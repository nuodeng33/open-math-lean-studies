import FirstSliceGCD019

/-! A uniform degree cap eliminates the dependence of the division
exponent on the specialized GCD. Each bound starts with the decoded
supports of the original equations. -/
namespace MultiplicationBudget.BReflection.TransferWide.System019.Cut.Slice
noncomputable section
open scoped Polynomial
set_option maxHeartbeats 4600000
set_option maxRecDepth 35000
variable {K : Type} [Field K]

def Cap (p : K[X]) (m : ℕ) : Prop := p.natDegree ≤ m

namespace Cap
variable {p q : K[X]} {i j : ℕ}

theorem widen (hp : Cap p i) (h : i ≤ j) : Cap p j := Nat.le_trans hp h
theorem add (hp : Cap p i) (hq : Cap q j) : Cap (p+q) (max i j) :=
  (Polynomial.natDegree_add_le p q).trans (max_le_max hp hq)
theorem sub (hp : Cap p i) (hq : Cap q j) : Cap (p-q) (max i j) :=
  (Polynomial.natDegree_sub_le p q).trans (max_le_max hp hq)
theorem neg (hp : Cap p i) : Cap (-p) i := Polynomial.natDegree_neg_le_of_le hp
theorem mul (hp : Cap p i) (hq : Cap q j) : Cap (p*q) (i+j) :=
  Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp hq)
theorem pow (hp : Cap p i) (k : ℕ) : Cap (p^k) (k*i) :=
  Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left k hp)
theorem const (x : K) : Cap (Polynomial.C x) 0 := (Polynomial.natDegree_C _).le
theorem num (K : Type) [Field K] (n : ℕ) : Cap (n:K[X]) 0 :=
  (Polynomial.natDegree_natCast _).le
theorem zero (K : Type) [Field K] : Cap (0:K[X]) 0 := Polynomial.natDegree_zero.le
theorem var (K : Type) [Field K] : Cap (Polynomial.X : K[X]) 1 := Polynomial.natDegree_X.le
end Cap

def sizeKey (w : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | n+1,j,k => k%32*w j + sizeKey w n (j+1) (k/32)

def baseDegree (j : ℕ) := if j=3 ∨ j=4 then 1 else 0
def liftDegree : ℕ → ℕ
  | 5 => 3
  | 7 => 4
  | 8 => 4
  | 9 => 8
  | j => baseDegree j

def small (r : Terms) (d : ℕ) :=
  r.all fun t => decide (sizeKey baseDegree 5 0 t.1 ≤ d)

def window (r : Terms) (d : ℕ) :=
  r.all fun t => decide (3-cost 10 0 t.1 + sizeKey liftDegree 10 0 t.1 ≤ d)

theorem key_cap (w : ℕ → ℕ) (s : ℕ → K[X]) (hs : ∀ i, Cap (s i) (w i)) :
    ∀ n j k, Cap (evalMKey s n j k) (sizeKey w n j k)
  | 0,_,_ => by simp [Cap,evalMKey,sizeKey]
  | n+1,j,k => ((hs j).pow (k%32)).mul (key_cap w s hs n (j+1) (k/32))

theorem small_cap (s : ℕ → K[X]) (hs : ∀ i, Cap (s i) (baseDegree i)) (d : ℕ) :
    ∀ p, small p d=true → Cap (evalSPoly 5 s p) d
  | [],_ => (Cap.zero K).widen (Nat.zero_le _)
  | (k,c)::p,ht => by
    simp only [small,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ht
    have hc := (Cap.num K c).mul (key_cap _ s hs 5 0 k)
    rw [zero_add] at hc
    exact (hc.add (small_cap s hs d p ht.2)).widen (max_le ht.1 le_rfl)

theorem window_cap (s : ℕ → K[X]) (hs : ∀ i, Cap (s i) (liftDegree i))
    {δ : K[X]} (hd : Cap δ 1) (d : ℕ) :
    ∀ p, window p d=true → Cap (homogenize δ s p) d
  | [],_ => (Cap.zero K).widen (Nat.zero_le _)
  | (k,c)::p,ht => by
    simp only [window,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ht
    have hc := (hd.pow (3-cost 10 0 k)).mul ((Cap.num K c).mul (key_cap _ s hs 10 0 k))
    rw [mul_one,zero_add] at hc
    exact (hc.add (window_cap s hs hd d p ht.2)).widen (max_le ht.1 le_rfl)

def linear (a : Slice K) := Cap a.h 1 ∧ Cap a.v 1

theorem primary_linear (d x f : K) : (primary d x f).linear :=
  ⟨Cap.var K,(((Cap.const (coeffH d x)).mul (Cap.var K)).add
    (Cap.const (restE d x))).neg.mul (Cap.const ((11*f)⁻¹))⟩

theorem secondary_linear (d x : K) : (secondary d x).linear :=
  ⟨(Cap.const _).widen (by decide : 0 ≤ 1),Cap.var K⟩

theorem exceptional_linear (x h : K) : (exceptional x h).linear :=
  ⟨(Cap.const h).widen (by decide : 0 ≤ 1),Cap.var K⟩

variable {a : Slice K} (ha : a.linear)
include ha

theorem base_cap (j : ℕ) : Cap (a.base j) (baseDegree j) := by
  by_cases hi : 5 ≤ j
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_comm]
    exact (Cap.zero K).widen (Nat.zero_le _)
  interval_cases j
  · exact Cap.const _
  · exact Cap.const _
  · exact Cap.const _
  · exact ha.1
  · exact ha.2

theorem den_cap : Cap a.den 1 := by
  have x := ((Cap.num K 11).mul ha.1).add ((Cap.num K 4).mul (Cap.const a.d))
  have y := x.add ((Cap.num K 8).mul (Cap.const a.f))
  have z := y.add ((Cap.num K 8).mul ha.2)
  exact (z.add ((Cap.num K 2).mul (Cap.const a.x))).add (Cap.num K 7)

theorem grad_cap : Cap a.grad 1 :=
  (Cap.num K 7).mul (((((Cap.num K 11).mul ha.1).add
    ((Cap.num K 4).mul (Cap.const a.d))).add ((Cap.num K 11).mul (Cap.const a.x))).add
      (Cap.num K 7))

theorem starter_cap {i n : ℕ} (h : small (baseTerms i) n=true) :
    Cap (a.starter i) n := small_cap a.base (base_cap ha) n _ h

theorem nu_cap : Cap a.nu 3 :=
  ((starter_cap ha (i:=3) (n:=3) (by decide +kernel)).add
    ((Cap.num K 5).mul ((starter_cap ha (i:=1) (n:=3) (by decide +kernel)).add
      (starter_cap ha (i:=2) (n:=2) (by decide +kernel))))).neg

theorem ns_cap : Cap a.ns 4 :=
  (((starter_cap ha (i:=1) (n:=3) (by decide +kernel)).mul (den_cap ha)).add
    ((Cap.const a.f).mul (nu_cap ha))).mul (Cap.const (a.x⁻¹))

theorem nr_cap : Cap a.nr 4 :=
  (((starter_cap ha (i:=2) (n:=2) (by decide +kernel)).mul (den_cap ha)).add
    (ha.2.mul (nu_cap ha))).mul (Cap.const (a.x⁻¹))

theorem nc_cap : Cap a.nc 8 := by
  have x := (starter_cap ha (i:=4) (n:=4) (by decide +kernel)).mul ((den_cap ha).pow 2)
  have y := (((Cap.num K 4).mul (Cap.const a.x)).mul (ns_cap ha)).mul (den_cap ha)
  have z := ((Cap.num K 2).mul (ns_cap ha)).mul (nr_cap ha)
  exact ((x.sub y).add z).mul (Cap.const ((9*a.x)⁻¹))

theorem lifted_cap (t : K) (j : ℕ) : Cap (a.lifted t j) (liftDegree j) := by
  by_cases hi : 10 ≤ j
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_comm]
    exact (Cap.zero K).widen (Nat.zero_le _)
  interval_cases j
  · exact base_cap ha 0
  · exact base_cap ha 1
  · exact base_cap ha 2
  · exact base_cap ha 3
  · exact base_cap ha 4
  · exact nu_cap ha
  · exact Cap.const t
  · exact ns_cap ha
  · exact nr_cap ha
  · exact (nc_cap ha).add ((((den_cap ha).pow 2).mul (grad_cap ha)).mul (Cap.const t))

theorem q_cap (i : Fin 3) (t : K) : Cap (a.quad i t) 12 := by
  apply window_cap (a.lifted t) (lifted_cap ha t) (den_cap ha)
  fin_cases i <;> decide +kernel

theorem c_cap (i : Fin 3) (t : K) : Cap (a.cube i t) 13 := by
  apply window_cap (a.lifted t) (lifted_cap ha t) (den_cap ha)
  fin_cases i <;> decide +kernel

theorem pivot_cap (t : K) : Cap (a.quad 2 t) 10 :=
  window_cap (a.lifted t) (lifted_cap ha t) (den_cap ha) _ _ (by decide +kernel)

theorem W_cap : Cap a.W 3 := (den_cap ha).pow 3

theorem qw_cap (i : Fin 3) : Cap (a.qw i) 1 := by
  fin_cases i
  · exact (Cap.const a.f).widen (by decide)
  · exact ha.2
  · exact den_cap ha

theorem lq_cap (i : Fin 3) : Cap (a.lq i) 12 :=
  ((q_cap ha i 1).sub (q_cap ha i 0)).add ((W_cap ha).mul (qw_cap ha i))

theorem a_cap : Cap a.pivotA 10 :=
  ((pivot_cap ha 1).sub (pivot_cap ha 0)).add ((W_cap ha).mul (qw_cap ha 2))

theorem b_cap : Cap a.pivotB 10 := pivot_cap ha 0

theorem sq_cap (i : Fin 3) : Cap (a.sq i) 13 :=
  (Cap.num K 16).mul (((c_cap ha i 1).add (c_cap ha i (-1))).sub
    ((Cap.num K 2).mul (c_cap ha i 0)))

theorem lc_cap (i : Fin 3) : Cap (a.lc i) 13 :=
  (((c_cap ha i 1).sub (c_cap ha i 0)).sub (sq_cap ha i)).sub
    ((W_cap ha).mul (Cap.const (weightC i)))

theorem vector_cap (i : Slot) :
    Cap (a.vector i).1 24 ∧ Cap (a.vector i).2 24 := by
  have hd := den_cap ha
  have hA := a_cap ha
  have hB := b_cap ha
  cases i with
  | inl i =>
    exact ⟨((hd.mul (lq_cap ha i)).sub ((qw_cap ha i).mul hA)).widen (by decide),
      ((hd.mul (q_cap ha i 0)).sub ((qw_cap ha i).mul hB)).widen (by decide)⟩
  | inr i =>
    have u := (W_cap ha).mul (hd.pow 2)
    have v := hd.mul (sq_cap ha i)
    have w := Cap.const (weightC (K:=K) i)
    have a1 := (u.mul (lc_cap ha i)).add (v.mul hA)
    have a2 := (u.mul (c_cap ha i 0)).add (v.mul hB)
    exact ⟨a1.add (w.mul ((hA.pow 2).add (((W_cap ha).mul hd).mul hB))),
      a2.add ((w.mul hA).mul hB)⟩

theorem test_cap (i : TestIndex) : Cap (a.testPoly i) 58 := by
  cases i with
  | inl ij =>
    obtain ⟨i,j⟩ := ij
    obtain ⟨h₁,h₂⟩ := vector_cap ha i
    obtain ⟨h₃,h₄⟩ := vector_cap ha j
    exact ((h₁.mul h₄).sub (h₂.mul h₃)).widen (by decide)
  | inr i =>
    obtain ⟨h₁,h₂⟩ := vector_cap ha i
    have p := ((W_cap ha).mul (den_cap ha)).mul (h₂.pow 2)
    have q := ((a_cap ha).neg.mul h₂).mul h₁
    have r := (b_cap ha).mul (h₁.pow 2)
    exact p.sub (q.add r)

theorem gcd_cap : Cap a.common 58 := by
  by_cases h : ∀ i, a.testPoly i=0
  · have hg : (0 : K[X]) ∣ a.common :=
      (divides_gcdRows a.testPoly Finset.univ.toList _).mpr fun i _ => by rw [h]
    have he : a.common=0 := zero_dvd_iff.mp hg
    rw [he]
    exact (Cap.zero K).widen (by decide)
  push Not at h
  obtain ⟨j,hj⟩ := h
  have hd : a.common ∣ a.testPoly j :=
    (divides_gcdRows a.testPoly Finset.univ.toList a.common).mp dvd_rfl j (by simp)
  exact (Polynomial.natDegree_le_of_dvd hd hj).trans (test_cap ha j)

theorem bounded_criterion [IsAlgClosed K] :
    a.excluded ↔ a.common ∣ a.den^59 := by
  constructor
  · intro h
    have hn : a.common.natDegree ≤ 58 := gcd_cap ha
    exact dvd_trans (show a.common ∣ a.den^(a.common.natDegree+1) from h)
      (pow_dvd_pow _ (Nat.succ_le_succ hn))
  intro h
  rw [excluded,←root_inclusion]
  intro y hy
  obtain ⟨u,hu⟩ := h
  have he := congrArg (ev y) hu
  rw [map_pow,map_mul,hy,zero_mul] at he
  exact Classical.byContradiction fun hn => pow_ne_zero 59 hn he

#print axioms q_cap
#print axioms c_cap
#print axioms test_cap
#print axioms gcd_cap
#print axioms bounded_criterion
end
end MultiplicationBudget.BReflection.TransferWide.System019.Cut.Slice
