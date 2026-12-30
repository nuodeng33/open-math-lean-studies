module

public import LogRank.ForkUniform
public import LogRank.ForkChannel
public import LogRank.ForkMerge
public import LogRank.ForkWalsh

/-! Asymmetric crossing for Walsh orbits, with all right-hand maps chosen after the projection. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fork

open Finset Real
open scoped Classical
open Matrix LogRank.Spread
variable {G L D : Type} [Fintype G] [Fintype L] [Fintype D] [AddCommGroup G]
variable {k n r t : ℕ} {a b : ℝ}

def power (f : G → D → ℝ) := (Fintype.card G:ℝ)⁻¹ * ∑ g, f g ⬝ᵥ f g

def factor (k : ℕ) (h l : ℝ) := 3086 * (h+l) / ((k:ℝ)+1)

def Tests (W : Frame G) (p : Law G) (s : G → G) (k : ℕ) : Prop :=
  ∀ (D L : Type) [Fintype D] [Fintype L]
    (Q : Matrix D (G × L) ℝ) (c : G → D → ℝ) (f : G → L → ℝ)
    (a : ℝ) (S : Finset G), 0 ≤ a →
    (∀ g x l, (Qᵀ *ᵥ c g) (x,l) = (Real.sqrt (p.val x) * W.char x (s g)) * f g l) →
    (∀ v : L → ℝ, power (fun g => signal W p id Q v (s g)) ≤ a*(v ⬝ᵥ v)) →
    (∀ y ∉ S, fourier W f y = 0) →
      power f * exp (-factor k (H p) (log (S.card:ℝ))) ≤ power c * a

theorem test (ht : Binary G) (W : Frame G) (p : Law G) (s P : G → G) (k : ℕ)
    (heq : ∀ x g, W.char (P x) g = W.char x (s g))
    (hp : ∀ q : Law G, ((k:ℝ)+1)*Fork.loss (law p P) q ≤ 3086*(H p + H q)) :
    Tests W p s k := by
  intro D L _ _ Q c f a S ha he hb hs
  have he' (g x l) : (Qᵀ *ᵥ c g) (x,l) = (Real.sqrt (p.val x)*W.char (P x) g) * f g l := by
    rw [heq,he]
  have hi (v : L → ℝ) : power (signal W p P Q v) ≤ a*(v ⬝ᵥ v) := by
    have hm : signal W p P Q v = fun g => signal W p id Q v (s g) := by
      funext g
      simp only [signal,heq,id_eq]
    rw [hm]
    exact hb v
  obtain ⟨R,hR,hv⟩ := merge W p P Q c f a he' hi
  apply restricted_test ht W (law p P) R c f a S _ hR hv _ hs ha
  intro q hq
  rw [factor,le_div_iff₀ (by positivity),mul_comm]
  exact (hp q).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (entropy_supp q hq) _) (by norm_num))

abbrev Cube (n : ℕ) := Fin n → ZMod 2

/-- An actual linear image of the input cube. Its kernel counts the repetitions. -/
theorem cross (p : Law (Cube n)) (k : ℕ) :
    ∃ A : Cube n →ₗ[ZMod 2] Cube n,
      log (Fintype.card (LinearMap.ker A):ℝ) ≤ 2*firstBill k*H p ∧ Tests (walsh n) p A k := by
  obtain ⟨P,_,hc,hd⟩ := dispersion (walsh_binary n) p k
  obtain ⟨A,ha,he⟩ := walsh_adj n P
  exact ⟨A,by rwa [he],test (walsh_binary n) (walsh n) p A P k ha hd⟩

end LogRank.Fork
