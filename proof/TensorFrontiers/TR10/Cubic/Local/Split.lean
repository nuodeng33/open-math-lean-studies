module

public import TensorFrontiers.TR10.Cubic.Local.Star

/-! A two-slot estimate on a moving maximal isotropic row space. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology Matrix
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Local

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]


open scoped Matrix

variable {σ : Place R} {P : Matrix κ ι R} {B : Finset ι} {S : Finset κ} {q : κ → R}

def Saturates (σ : Place R) (P : Matrix κ ι R) (S : Finset κ) (B : Finset ι)
    (q : κ → R) : Prop :=
  ∀ y : κ → ℂ, (∀ j ∈ B, starForm S (σ.res ∘ q) (fun t => σ.res (P t j)) y = 0) →
    ∃ a : ι → ℂ, ∀ t ∈ S, y t = rows (P.map σ.res) B a t

omit [Fintype ι] [Fintype κ] in
theorem lift_pair {θ b : R} {x : κ → R}
    (h : ∀ j ∈ B, θ ∣ b * starForm S q x (fun t => P t j)) (a : ι → R) :
    θ ∣ b * starForm S q x (rows P B a) := by
  rw [star_rows,Finset.mul_sum]
  apply Finset.dvd_sum
  intro i hi
  rw [mul_left_comm]
  exact dvd_mul_of_dvd_right (h _ hi) _

variable [IsDomain R] [DecidableEq ι] [DecidableEq κ]

theorem star_project (hm : Saturates σ P S B q) (x : κ → R)
    (hx : ∀ t ∈ S, σ.res (x t) = 0) (θ b : R)
    (hB : ∀ i ∈ B, ∀ j ∈ B,
      θ ∣ b * starForm S q (fun t => P t i) (fun t => P t j))
    (hX : ∀ i ∈ B, θ ∣ b * starForm S q (fun t => P t i) x) :
    ∃ a : ι → R, σ.res ∘ a = 0 ∧ ∀ t ∈ S, θ ∣ b * (x t - rows P B a t) := by
  let M := block P S B
  obtain ⟨L,hL,hker⟩ := choose_gauge (M.map σ.res) 0
  have he : σ.res ∘ cut S x = 0 := by
    funext t
    by_cases ht : t ∈ S
    · simp [cut,ht,hx _ ht]
    simp [cut,ht]
  obtain ⟨a,ha,haL⟩ := project σ M L hL (cut S x) (by rw [he,mulVec_zero])
  refine ⟨a,ha,?_⟩
  let z := cut S x - M *ᵥ a
  have hz (t) (ht : t ∈ S) : z t = x t - rows P B a t := by
    simp [z, M,block_eval,cut,ht]
  have hz' (t) (ht : t ∉ S) : z t = 0 := by
    simp [z,M,block_eval,cut,ht]

  have hD (j) (hj : j ∈ B) : θ ∣ b * starForm S q (fun t => P t j) z := by
    have hh : starForm S q (fun t => P t j) z =
        starForm S q (fun t => P t j) (x - rows P B a) :=
      Finset.sum_congr rfl fun t ht => by rw [hz t ht];rfl
    rw [hh, star_sub,mul_sub]
    exact dvd_sub (hX _ hj) (lift_pair (hB _ hj) _)
  rcases leading σ z θ b with hd | ⟨r,u,hzu,hn,hu⟩
  · exact fun t ht => by rw [← hz t ht];exact hd _
  have hr : r ≠ 0 := by
    intro h
    exact hn (by rw [h,mul_zero];exact dvd_zero _)
  have hzero : L.map σ.lift *ᵥ u = 0 := by
    change L.map σ.lift *ᵥ z = 0 at haL
    rw [hzu, mulVec_smul] at haL
    exact (smul_eq_zero.mp haL).resolve_left hr
  have hres : L *ᵥ (σ.res ∘ u) = 0 := by
    have H := res_mulVec σ (L.map σ.lift) u
    rw [hzero,lift_matrix] at H
    simpa using H.symm
  obtain ⟨d,hd⟩ := hm (σ.res ∘ u) (by
    intro i hi
    change starForm S (σ.res ∘ q) (σ.res ∘ (fun t => P t i)) (σ.res ∘ u) = 0
    rw [← star_res]
    have ht := hD i hi
    rw [hzu,star_smul,← mul_assoc] at ht
    exact place_zero σ hn ht)
  have heq : σ.res ∘ u = (0:ℂ) • (0 : κ → ℂ) + M.map σ.res *ᵥ d := by
    rw [zero_smul,zero_add,show M = block P S B from rfl,res_block,block_eval]
    funext t
    by_cases ht : t ∈ S
    · rw [hd t ht];simp [cut,ht]
    have hh := hz' t ht
    rw [hzu,Pi.smul_apply,smul_eq_mul] at hh
    simp [cut,ht,(mul_eq_zero.mp hh).resolve_left hr]
  obtain ⟨v,h0⟩ := hker _ _ _ heq hres
  exact (hu (by simpa using h0)).elim

theorem star_tiny (hm : Saturates σ P S B q) (x y : κ → R)
    (hx : ∀ t ∈ S, σ.res (x t) = 0) (hy : ∀ t ∈ S, σ.res (y t) = 0)
    (θ b : R)
    (hB : ∀ i ∈ B, ∀ j ∈ B, θ ∣ b * starForm S q (fun t => P t i) (fun t => P t j))
    (hX : ∀ i ∈ B, θ ∣ b * starForm S q (fun t => P t i) x)
    (hY : ∀ i ∈ B, θ ∣ b * starForm S q (fun t => P t i) y) :
    Tiny σ θ (b * starForm S q x y) := by
  obtain ⟨a,ha,hd⟩ := star_project hm x hx θ b hB hX
  rw [star_swap,show x = (x - rows P B a) + rows P B a from (sub_add_cancel _ _).symm]
  have hadd : starForm S q y (x - rows P B a + rows P B a) =
      starForm S q y (x - rows P B a) + starForm S q y (rows P B a) := by
    unfold starForm
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  rw [hadd,mul_add]
  apply Tiny.add
  · rw [starForm,Finset.mul_sum]
    apply Tiny.sum
    intro t ht
    rw [Pi.sub_apply, show b * (q t * y t * (x t - rows P B a t)) =
      (b * (x t - rows P B a t)) * y t * q t by ring]
    exact (Tiny.of_mem (hd t ht) (hy t ht)).mul _
  rw [star_rows,Finset.mul_sum]
  apply Tiny.sum
  intro j hj
  rw [star_swap, mul_comm (a j), ← mul_assoc]
  exact Tiny.of_mem (hY j hj) (congrFun ha j)

end TensorFrontiers.TR10.Cubic.Local
