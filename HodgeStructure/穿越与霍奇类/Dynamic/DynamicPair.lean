import DynamicGram
import DynamicChart
import RealOptimal
open Finset Filter OrderWindow
open scoped Topology Classical
noncomputable section
namespace ScalarDecision

variable {s n : ℕ} {T : Finset ℕ}

open BoundaryGram

variable {R η : ℝ}

abbrev Rows (s : ℕ) := Fin (s+1) → Fin (s+1) → ℝ
abbrev Coeff (s : ℕ) := Fin (s+1) → ℝ

theorem distinct_near (s : ℕ) : ∀ᶠ x in 𝓝 (base s), Function.Injective x.2 := by
  have h : ∀ᶠ x : Point s in 𝓝 (base s),
      ∀ i j : Fin s, i ≠ j → x.2 i ≠ x.2 j := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    by_cases he : i = j
    · exact Filter.Eventually.of_forall fun _ h => (h he).elim
    have hop : IsOpen {x : Point s | x.2 i ≠ x.2 j} :=
      isOpen_ne_fun ((continuous_apply i).comp continuous_snd)
        ((continuous_apply j).comp continuous_snd)
    have ht : ∀ᶠ x in 𝓝 (base s), x.2 i ≠ x.2 j :=
      hop.mem_nhds (fun h => he (base_distinct _ h))
    exact ht.mono fun _ hh _ => hh
  exact h.mono fun _ hh i j e => by_contra fun ne => hh i j ne e

/-- A single realization works for every horizon. -/
theorem realize_all (hR : R ≠ 0) (hη : 0 < η) (x : Point s)
    (hx : Interior x) (hi : Function.Injective x.2) :
    ∃ z : Rows s, ∃ c : Coeff s, (∃ a, z a = 0) ∧ (entries z).card = s ∧
      (∀ j, moment z c 0 j = (η/R^2)^(j+1) * sample (j+1) x) ∧
      ∀ n, score z c R n = price η n x := by
  have ht := div_pos hη (sq_pos_of_ne_zero hR)
  have ha (i : Fin s) : 0 < η/R^2 * x.2 i := mul_pos ht (hx.2 i)
  obtain ⟨z,c,ha',hz,hm⟩ := positive_realization_exact (fun i => η/R^2 * x.2 i) x.1 ha hx.1
  have he (j : ℕ) : moment z c 0 j = (η/R^2)^(j+1) * sample (j+1) x := by
    rw [hm,sample,mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_pow];ring
  have hf : Function.Injective (fun i => η/R^2 * x.2 i) :=
    fun _ _ h => hi (mul_left_cancel₀ ht.ne' h)
  refine ⟨z,c,ha',by rw [hz,card_image_of_injective _ hf,card_univ,Fintype.card_fin],he,?_⟩
  intro n
  change (∑ i ∈ range n, (R^(i+1))^2 * moment z c 0 i) = _
  unfold price
  refine sum_congr rfl fun j _ => ?_
  rw [he,← mul_assoc,← pow_mul, Nat.mul_comm _ 2,pow_mul,← mul_pow,mul_div_cancel₀ _ (pow_ne_zero _ hR)]

/-- The baseline data are independent of the horizon as well as the policy.
Each rival has exactly the same number of distinct nonzero Gram entries. -/
theorem all_pairs (s : ℕ) (hR : R ≠ 0) :
    ∃ z : Rows s, ∃ c : Coeff s, (∃ a, z a = 0) ∧ (entries z).card = s ∧
      ∀ n : ℕ, ∀ T : Finset ℕ, (∀ i ∈ T, 0 < i) → Short s n T →
        ∃ y : Rows s, ∃ w : Coeff s, (∃ a, y a = 0) ∧ (entries y).card = s ∧
          probes y w T = probes z c T ∧ score y w R n ≠ score z c R n := by
  obtain ⟨η,hη,hh⟩ := all_scales
  obtain ⟨z,c,ha,hz,hm,hp⟩ := realize_all hR hη (base s) (base_pos s) (base_distinct s)
  refine ⟨z,c,ha,hz,fun n T ht hs => ?_⟩
  obtain ⟨v,hv,hv'⟩ := hh s n T hs
  have hN : {x : Point s | Interior x ∧ Function.Injective x.2} ∈ 𝓝 (base s) :=
    (interior_near s).and (distinct_near s)
  obtain ⟨x,⟨hx,hxi⟩,hxe,hxp⟩ := chart_move_near hN hs.1.le v hv hv'
  obtain ⟨y,w,hy,hw,hv,hq⟩ := realize_all hR hη x hx hxi
  refine ⟨y,w,hy,hw,?_,by rwa [hp,hq]⟩
  funext k
  unfold probes
  rw [hv, hm, Nat.sub_add_cancel (ht _ k.property), hxe k k.property]

end ScalarDecision
end
