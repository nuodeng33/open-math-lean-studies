module

public import TR03.ReverseScalar
public import TR03.ReverseSpread
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Comparing the symmetric-polynomial objectives of a balanced
precision spectrum and its positive extension. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Reverse
open Finset
variable {r n k : ℕ} {μ : Fin (2*r) → ℝ} {S : Finset (Fin (2*r))}
  {u δ : ℝ}

theorem cutoff (hμ : Positive μ) (hr : 0 < r) :
    ∃ (S : Finset (Fin (2*r))) (u : ℝ), 0 < u ∧ 2*S.card ≤ 3*r ∧
      r ≤ 2*(S.card + 1 - r) ∧ (∀ j ∈ S, u ≤ μ j) ∧ (∀ j ∉ S, μ j ≤ u) := by
  let h := 3*r/2
  have hh : h < 2*r := by unfold h; omega
  let σ := Tuple.sortDesc μ
  let e : Fin h ↪ Fin (2*r) := ⟨fun i => σ (Fin.castLE hh.le i),
    σ.injective.comp (Fin.castLE_injective hh.le)⟩
  let S := univ.map e
  let z : Fin (2*r) := ⟨h,hh⟩
  have hc : S.card = 3*r/2 := by rw [card_map,card_univ,Fintype.card_fin]
  refine ⟨S,μ (σ z),hμ _,by omega,by omega,?_,?_⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := mem_map.mp hj
    exact Tuple.antitone_sortDesc μ (show Fin.castLE hh.le i ≤ z from i.isLt.le)
  intro j hj
  obtain ⟨i,rfl⟩ := σ.surjective j
  refine Tuple.antitone_sortDesc μ (show z ≤ i from ?_)
  by_contra! hlt
  exact hj (mem_map.mpr ⟨⟨i.val,hlt⟩,mem_univ _,rfl⟩)

theorem upper_rho (hμ : Positive μ) (hr : 0 < r)
    (hw : r ≤ 2*(S.card+1-r)) (e : S ↪ Fin n) (hu : 0 < u)
    (hd : 0 < δ) (hu' : δ ≤ u) (hM : n*δ ≤ r*u)
    (hS : ∀ i ∈ S, u ≤ μ i) :
    rho univ (r-1) (inflate e (fun i => μ i.val) δ) ≤
      12*rho univ (r-1) μ := by
  let l : Fin n → ℝ := inflate e (fun i => μ i.val) δ
  let s := univ.map e
  let g := S.card + 1 - r
  have hl : Positive l := inflated_pos _ (fun i => hμ i.val) hd
  have hg : 0 < g := by unfold g; omega
  have hc : s.card+1 = g+r := by
    unfold g s
    rw [card_map,card_univ,Fintype.card_coe]
    omega
  have hm : ∑ i ∈ sᶜ, l i ≤ (g:ℝ)*(2*u) := by
    have he : ∑ i ∈ sᶜ, l i = ∑ _i ∈ sᶜ, δ :=
      sum_congr rfl fun i hi => inactive _ _ _ (mem_compl.mp hi)
    have hi : ∑ _i ∈ sᶜ, δ ≤ ∑ _i : Fin n, δ :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hd.le
    rw [sum_const (s := univ),card_univ,Fintype.card_fin,nsmul_eq_mul] at hi
    have hwr : (r:ℝ) ≤ 2*g := by exact_mod_cast hw
    rw [he]
    exact hi.trans (hM.trans (by linarith only [mul_le_mul_of_nonneg_right hwr hu.le]))
  have hcmp := rho_slack hl hr hg hw hc disjoint_compl_right (by positivity : 0 ≤ 2*u) hm
  rw [union_compl] at hcmp
  have hs : rho s (r-1) (fun i => l i+2*u) =
      rho S (r-1) (fun i => μ i+δ+2*u) := by
    let ι' : S ↪ Fin (2*r) := ⟨Subtype.val,Subtype.val_injective⟩
    have he : univ.map ι' = S := by
      ext i
      constructor
      · intro hi
        obtain ⟨j,_,rfl⟩ := mem_map.mp hi
        exact j.property
      intro hi
      exact mem_map.mpr ⟨⟨i,hi⟩,mem_univ _,rfl⟩
    have hh : ∀ i : S, l (e i)+2*u = μ i.val+δ+2*u := fun i =>
      congrArg (· + 2*u) (active e (fun j => μ j.val) δ i)
    calc
      _ = rho univ (r-1) (fun i : S => l (e i)+2*u) := by
        rw [rho,rho,elem_embedding,elem_embedding]
        rfl
      _ = rho (univ.map ι') (r-1) (fun i => μ i+δ+2*u) := by
        rw [rho,rho,elem_embedding,elem_embedding]
        exact congrArg₂ (· / ·) (elem_congr (fun i _ => hh i) _) (elem_congr (fun i _ => hh i) _)
      _ = _ := by rw [he]
  rw [hs] at hcmp
  have hp : Positive (fun i => μ i+δ+2*u) := fun i => by
    have := hμ i
    positivity
  have hp' : Positive (fun i => 4*μ i) := fun i => mul_pos (by norm_num) (hμ i)
  have hq : r-1 ≤ S.card := by omega
  have h₁ := rho_mono hp hp' (s := S) (fun i hi => by linarith only [hu',hS i hi]) (r-1) hq
  rw [rho_smul _ _ _ (by norm_num : (0:ℝ)<4)] at h₁
  have h₂ := rho_subset hμ (subset_univ S) hq
  change rho univ (r-1) l ≤ _
  linarith only [hcmp,h₁,h₂]

theorem y_rho {a b : ℕ} {l : Fin a → ℝ} (hl : Positive l) (h : b+r=a) (hr : 0 < r) :
    y b (recip l) = ((b:ℝ)+1)/rho univ (r-1) l := by
  have hi : b+r=Fintype.card (Fin a) := by rwa [Fintype.card_fin]
  rw [y_compl (recip_pos hl) hi hr,recip_recip,rho,show r-1+1=r by omega,div_div_eq_mul_div,
    mul_div_assoc]

theorem bound_y {l : Fin n → ℝ} (hμ : Positive μ) (hl : Positive l)
    (hr : 0 < r) (hn : 2*r ≤ n) (hk : k+r=n)
    (hb : rho univ (r-1) l ≤ 12*rho univ (r-1) μ) :
    (n:ℝ) * y r (recip μ) ≤ 24*r * y k (recip l) := by
  have hp : 0 < rho univ (r-1) l := rho_pos hl (by rw [card_univ,Fintype.card_fin]; omega)
  have hq : 0 < rho univ (r-1) μ := rho_pos hμ (by rw [card_univ,Fintype.card_fin]; omega)
  rw [y_rho hμ (show r+r=2*r by omega) hr,y_rho hl hk hr,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff₀ hq hp]
  have he : (n:ℝ)*((r:ℝ)+1) ≤ 2*r*((k:ℝ)+1) := by
    have h₁ : (1:ℝ) ≤ r := by exact_mod_cast hr
    have h₂ : (2:ℝ)*r ≤ n := by exact_mod_cast hn
    have h₃ : (k:ℝ)+r=n := by exact_mod_cast hk
    linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂),
      congrArg (fun z : ℝ => 2*r*z) h₃]
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (n:ℝ)*(r+1))).trans
    (by linarith only [mul_le_mul_of_nonneg_right he hq.le])

end TR03.Reverse
