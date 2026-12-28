import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
set_option autoImplicit false
namespace MenuBounds
open Finset

/-! The interval, finite-menu and integer parts of the proofs.
All geometric and topological reductions are in the accompanying notes. -/

section Clipping
variable {ι : Type} [Fintype ι]

theorem clip (g : ι → ℝ) (b : ℝ)
    (hp : ∀ i, 0 < g i) (hs : ∑ i, g i = 1)
    (hc : 1 ≤ (Fintype.card ι:ℝ)*b) :
    ∃ l : ℝ, 1 ≤ l ∧ ∑ i, min b (l*g i) = 1 := by
  classical
  let high := 1 + ∑ i, b / g i
  have hb : 0 < b := by
    by_contra! h
    have hz : (Fintype.card ι:ℝ)*b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  have hn : ∀ i ∈ (univ : Finset ι), 0 ≤ b/g i :=
    fun i _ => le_of_lt (div_pos hb (hp i))
  have hi : 1 ≤ high := by
    unfold high
    exact le_add_of_nonneg_right (sum_nonneg hn)
  let f := fun l : ℝ => ∑ i, min b (l*g i)
  have hf : Continuous f :=
    continuous_finsetSum _ fun i _ =>
      continuous_const.min (continuous_id.mul continuous_const)
  have h₁ : f 1 ≤ 1 := by
    calc
      _ ≤ ∑ i, g i := sum_le_sum fun i _ => by simp
      _ = 1 := hs
  have h₂ : 1 ≤ f high := by
    have e : f high = ∑ _i : ι, b := by
      apply sum_congr rfl
      intro i hu
      apply min_eq_left
      apply (div_le_iff₀ (hp i)).mp
      have l := single_le_sum hn hu
      unfold high
      linarith
    rw [e,sum_const,card_univ,nsmul_eq_mul]
    exact hc
  obtain ⟨l,hl,he⟩ := intermediate_value_Icc hi hf.continuousOn
    (show (1:ℝ) ∈ Set.Icc (f 1) (f high) from ⟨h₁,h₂⟩)
  exact ⟨l,hl.1,he⟩

theorem clip_unique (g : ι → ℝ) (b x y : ℝ) (hp : ∀ i, 0 ≤ g i)
    (hx : ∑ i, min b (x*g i) = 1) (hy : ∑ i, min b (y*g i) = 1) :
    ∀ i, min b (x*g i) = min b (y*g i) := by
  suffices H : ∀ s t : ℝ, s ≤ t →
      ∑ i, min b (s*g i) = 1 → ∑ i, min b (t*g i) = 1 →
      ∀ i, min b (s*g i) = min b (t*g i) by
    rcases le_total x y with h|h
    · exact H x y h hx hy
    · exact fun i => (H y x h hy hx i).symm
  intro s t h hs ht i
  have le : ∀ i, min b (s*g i) ≤ min b (t*g i) :=
    fun j => min_le_min_left _ (mul_le_mul_of_nonneg_right h (hp j))
  by_contra hn
  have hl := sum_lt_sum (s := univ) (fun j _ => le j)
    ⟨i,mem_univ _,lt_of_le_of_ne (le i) hn⟩
  linarith

theorem equality_forces_uniform (g : ι → ℝ) (b : ℝ) (hs : ∑ i, g i=1)
    (hb : (Fintype.card ι:ℝ)*b=1) (hm : ∀ i, g i ≤ b) : ∀ i, g i=b := by
  intro i
  by_contra hn
  have h := sum_lt_sum (s:=univ) (f:=g) (g:=fun _ => b) (fun j _ => hm j)
    ⟨i,mem_univ i,lt_of_le_of_ne (hm i) hn⟩
  rw [hs,sum_const,card_univ,nsmul_eq_mul,hb] at h
  exact (lt_irrefl _ h)

end Clipping

section Menu
variable {ι Ω : Type} [Fintype ι] [Nonempty ι]

/-- Filling unused units does not decrease a coordinate. -/
theorem fill (x : ι → ℕ) (n : ℕ) (h : ∑ i,x i ≤ n) :
    ∃ y : ι → ℕ, (∑ i,y i) = n ∧ ∀ i, x i ≤ y i := by
  classical
  obtain ⟨j⟩ := ‹Nonempty ι›
  let y := fun i => x i + if i=j then n-(∑ p,x p) else 0
  refine ⟨y,?_,fun i => Nat.le_add_right _ _⟩
  dsimp [y]
  rw [sum_add_distrib]
  simp
  omega

/-- Here k denotes the capacity minus one. This saturated extension agrees
with the radius expression when 2*l is strictly below capacity. -/
theorem delay_coordinate (k : ℕ) :
    Monotone (fun l : ℕ => (1:ℝ) / (2*((k-2*l:ℕ)+1 : ℝ))) := by
  intro a b h
  exact one_div_le_one_div_of_le (by positivity) (by
    have h₁ : ((k-2*b:ℕ) : ℝ) ≤ ((k-2*a:ℕ) : ℝ) := by exact_mod_cast (show k-2*b ≤ k-2*a by omega)
    linarith)

/-- An exact joint value for every coordinatewise nondecreasing
criterion, expressed as matching upper-level-set tests. The geometric
part supplying the hypotheses is not used in this reduction. -/
theorem threshold (n : ℕ) (E : Ω → ι → ℝ) (w : ι → ℕ → ℝ)
    (hm : ∀ i, Monotone (w i))
    (lo : ∀ l : ι → ℕ, (∑ i,l i) = n → ∃ x, ∀ i, w i (l i) ≤ E x i)
    (hi : ∀ x, ∃ l : ι → ℕ, (∑ i,l i) ≤ n ∧ ∀ i, E x i ≤ w i (l i))
    (F : (ι → ℝ) → ℝ) (hf : Monotone F) (B : ℝ) :
    (∀ x, F (E x) ≤ B) ↔
      (∀ l : ι → ℕ, (∑ i,l i) = n → F (fun i => w i (l i)) ≤ B) := by
  constructor
  · intro h l hl
    obtain ⟨x,hx⟩ := lo l hl
    exact (hf (show (fun i => w i (l i)) ≤ E x from hx)).trans (h x)
  · intro h x
    obtain ⟨l,hl,hx⟩ := hi x
    obtain ⟨m,he,hg⟩ := fill l n hl
    exact (hf (show E x ≤ (fun i => w i (m i)) from
      fun i => (hx i).trans (hm i (hg i)))).trans (h m he)

theorem sharp_floor (n : ℕ) :
    IsGreatest {u : ℕ | ∃ l : ι → ℕ, (∑ i,l i)=n ∧ ∀ i, u ≤ l i}
      (n/Fintype.card ι) := by
  constructor
  · let a := fun _ : ι => n/Fintype.card ι
    have ha : ∑ i,a i ≤ n := by
      simpa [a] using Nat.mul_div_le n (Fintype.card ι)
    obtain ⟨m,he,hg⟩ := fill a n ha
    exact ⟨m,he,hg⟩
  · rintro b ⟨l,he,hb⟩
    apply (Nat.le_div_iff_mul_le (Fintype.card_pos (α:=ι))).mpr
    have h := sum_le_sum (s:=univ) (f:=fun _ => b) (g:=l) (fun i _ => hb i)
    simpa [he,Nat.mul_comm] using h

end Menu

section Central

/-- After integral tensor saturation, the top matching coefficient
is odd. This step reads its parity in the center. -/
theorem odd_residue (a d R t : ℤ)
    (hd : d=1024*((2*t+1)*a+2*R)) :
    1024 ∣ d ∧ (d/1024)%2=a%2 ∧ (d%2048=1024 → a≠0) := by
  have e : d=1024*a+2048*(t*a+R) := by rw [hd]; ring
  omega

theorem exclude_first (a d : ℤ) (hc : (d/1024)%2=a%2)
    (hdiv : 1024 ∣ d) (hd : 0<d) (ha : a≠0 → 2048 ≤ d) :
    2048 ≤ d ∧ (d%2048=1024 → 3072 ≤ d) := by
  by_cases h : a=0
  · omega
  · have := ha h
    omega

theorem simultaneous (a d t u v R S : ℤ)
    (hd : d=1024*((2*u+1)*a+2*R)) (ht : t=512*((2*v+1)*a+2*S)) :
    (d/1024)%2=(t/512)%2 := by
  have e₁ : d=1024*a+2048*(u*a+R) := by rw [hd]; ring
  have e₂ : t=512*a+1024*(v*a+S) := by rw [ht]; ring
  omega

theorem odd_neighbors (x y t : ℤ)
    (hn : 4*x*y ≤ 9) (ht : t^2 < 4*x*y) (ho : t%2=1) :
    t=1 ∨ t= -1 := by
  by_contra h
  have : t ≤ -3 ∨ 3 ≤ t := by omega
  rcases this with h|h <;> nlinarith

end Central

section Profiles
/-- The simultaneous missing-count inequality on the Hopf sphere. -/
theorem two_profiles {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (6-a)+(6-b) ≤ 3 ↔ 3 ≤ a ∧ 3 ≤ b ∧ 9 ≤ a+b := by
  omega

theorem optimal_profiles (a b : ℕ) :
    (6-a)+(6-b) ≤ 3 ∧ a+b=9 ↔
    (a=3 ∧ b=6) ∨ (a=4 ∧ b=5) ∨ (a=5 ∧ b=4) ∨ (a=6 ∧ b=3) := by
  omega

theorem face_index {k h V E C S N U : ℤ}
    (hp : h ≠ 0) (hh : k=h+2)
    (ht : 2*(E-V)=h*(h+1)*C) (hs : S=k*V-2*E)
    (hn : h*N=S) (hu : U= -k*V+k*N) :
    U= -k*(k-1)*C := by
  apply mul_left_cancel₀ hp
  subst k
  rw [hu]
  linear_combination -(h+2) * ht + (h+2)*hn + (h+2)*hs

theorem integer_capacity {M g r : ℤ} (ht : 1 ≤ r)
    (h : 2*M ≤ 2*(2*g+r-2)) : max 1 (M+2-2*g) ≤ r := by
  omega
end Profiles
end MenuBounds
