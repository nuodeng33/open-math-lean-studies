module

public import RankCompetition.TR05.JetHomogeneous

/-!
For each block keep only the initial amplitude and all the coefficient vectors of the angular partial derivatives. Differentiation recovers every later radial column.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group RankCompetition.TR05.Confluence
variable {K Q I : Type} {b : I → ℕ} [DecidableEq K]

def term (U : Q → ℝ[X]) (j : ℕ) : Q → ℝ := fun q => (U q).coeff j

def basePoly (A : Q → Finset K) (p : K → ℝ[X]) (q : Q) : ℝ[X] :=
  ∏ k ∈ A q, p k

def anglePoly (A : Q → Finset K) (p : K → ℝ[X]) (k : K) (q : Q) : ℝ[X] :=
  if k ∈ A q then ∏ j ∈ (A q).erase k, p j else 0

abbrev Slots (b : I → ℕ) (K : Type) := Σ i : I, Option (K × Fin (b i))

def beams (A : Q → Finset K) (p : I → K → ℝ[X]) : Slots b K → Q → ℝ
  | ⟨i,none⟩ => term (basePoly A (p i)) 0
  | ⟨i,some (k,j)⟩ => term (anglePoly A (p i) k) j.val

def room (A : Q → Finset K) (p : I → K → ℝ[X]) (b : I → ℕ) :=
  Submodule.span ℝ (Set.range (beams (b := b) A p))

omit [DecidableEq K] in
theorem coeff_mix (S : Submodule ℝ (Q → ℝ)) (V : Q → ℝ[X]) (g : ℝ[X]) (d : ℕ)
    (h : ∀ a, a ≤ d → term V a ∈ S) : term (fun q => V q * g) d ∈ S := by
  have he : term (fun q => V q * g) d =
      ∑ e ∈ Finset.antidiagonal d, g.coeff e.2 • term V e.1 := by
    funext q
    simp only [term,coeff_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact sum_congr rfl fun a _ => mul_comm _ _
  rw [he]
  exact S.sum_mem fun a ha => S.smul_mem _ (h _ (Nat.le.intro (mem_antidiagonal.mp ha)))

theorem angle_in (A : Q → Finset K) (p : I → K → ℝ[X]) (b : I → ℕ)
    (i : I) (k : K) {d : ℕ} (hd : d < b i) : term (anglePoly A (p i) k) d ∈ room A p b :=
  Submodule.subset_span ⟨⟨i,some (k,⟨d,hd⟩)⟩,rfl⟩

theorem base_through [Fintype K] (A : Q → Finset K) (p : I → K → ℝ[X]) (b : I → ℕ)
    (i : I) {d : ℕ} (hd : d ≤ b i) : term (basePoly A (p i)) d ∈ room A p b := by
  cases d with
  | zero => exact Submodule.subset_span ⟨⟨i,none⟩,rfl⟩
  | succ d =>
    have he : ((d:ℝ)+1) • term (basePoly A (p i)) (d+1) =
        ∑ k, term (fun q => anglePoly A (p i) k q * derivative (p i k)) d := by
      funext q
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,term,basePoly]
      rw [mul_comm,← coeff_derivative,derivative_prod_finset,← lcoeff_apply,map_sum]
      simp only [← lcoeff_apply,anglePoly,ite_mul,zero_mul,apply_ite (lcoeff ℝ d),map_zero]
      rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    have hc : (d:ℝ)+1 ≠ 0 := by positivity
    rw [← inv_smul_smul₀ hc (term _ _),he]
    exact (room A p b).smul_mem _ ((room A p b).sum_mem fun k _ =>
      coeff_mix _ _ _ _ (fun _ ha => angle_in A p b i k (by omega)))

theorem base_in [Fintype K] (A : Q → Finset K) (p : I → K → ℝ[X]) (b : I → ℕ)
    (i : I) {d : ℕ} (hd : d < b i) : term (basePoly A (p i)) d ∈ room A p b :=
  base_through A p b i hd.le

end RankCompetition.TR05.Jet
