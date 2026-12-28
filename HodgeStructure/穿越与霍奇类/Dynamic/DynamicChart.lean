import DynamicScale
open Finset Filter OrderWindow
open scoped Topology Classical
noncomputable section
namespace ScalarDecision

variable {s n : ℕ} {T : Finset ℕ}

/-- Observed orders paired with the single target price. -/
def chart (T : Finset ℕ) (η : ℝ) (n : ℕ) (x : Point s) : (T → ℝ) × ℝ :=
  ((fun k => sample k.val x),price η n x)

theorem chart_strict (T : Finset ℕ) (η : ℝ) (n s : ℕ) :
    HasStrictFDerivAt (chart T η n) ((waves s T).prod (change η n s)) (base s) := by
  have he : HasStrictFDerivAt (fun x : Point s => fun k : T => sample k.val x)
      (waves s T) (base s) := hasStrictFDerivAt_pi.mpr fun k => sample_deriv s k.val
  exact he.prodMk (price_deriv η n s)

theorem chart_onto {η : ℝ} (ht : T.card ≤ 2*s) (v : Point s)
    (hv : ∀ k ∈ T, tangent s k v = 0) (hne : change η n s v ≠ 0) :
    Function.Surjective ((waves s T).prod (change η n s)) := by
  rintro ⟨f,y⟩
  obtain ⟨x,hx⟩ := prescribe ht (fun k => if hk : k ∈ T then f ⟨k,hk⟩ else 0)
  let t := (y - change η n s x) / change η n s v
  refine ⟨x+t • v, Prod.ext ?_ ?_⟩
  · funext k
    change tangent s k.val (x+t • v) = f k
    rw [map_add,map_smul,hv k.val k.property,hx k.val k.property,dite_eq_left k.property,
      smul_zero,add_zero]
  change change η n s (x+t • v) = y
  rw [map_add,map_smul,smul_eq_mul,show t = _ from rfl,div_mul_cancel₀ _ hne]
  abel

theorem chart_move_near {A : Set (Point s)} (hA : A ∈ 𝓝 (base s)) {η : ℝ} (ht : T.card ≤ 2*s) (v : Point s)
    (hv : ∀ k ∈ T, tangent s k v = 0) (hne : change η n s v ≠ 0) :
    ∃ x : Point s, x ∈ A ∧
      (∀ k ∈ T, sample k x = sample k (base s)) ∧ price η n x ≠ price η n (base s) := by
  let F : Point s → (T → ℝ) × ℝ := chart T η n
  have hm : Filter.map F (𝓝 (base s)) = 𝓝 (F (base s)) :=
    (chart_strict T η n s).map_nhds_eq_of_surj
      (LinearMap.range_eq_top.mpr (chart_onto ht v hv hne))
  have hi : F '' A ∈ 𝓝 (F (base s)) := by
    rw [← hm]
    exact Filter.image_mem_map hA
  have htend : Tendsto (fun y : ℝ => ((F (base s)).1,y))
      (𝓝 (price η n (base s))) (𝓝 (F (base s))) := by
    exact (continuous_const.prodMk continuous_id).continuousAt
  have he : ∀ᶠ y in 𝓝 (price η n (base s)), ((F (base s)).1,y) ∈ F '' A :=
    htend.eventually hi
  obtain ⟨y,hy,x,hx,hx'⟩ := he.exists_lt
  refine ⟨x,hx,fun k hk => congrFun (congrArg Prod.fst hx') ⟨k,hk⟩,?_⟩
  exact ne_of_eq_of_ne (congrArg Prod.snd hx') hy.ne

/-- Move the price while keeping every requested sample *exactly*
fixed, staying inside the positive parameter domain. -/
theorem chart_move {η : ℝ} (ht : T.card ≤ 2*s) (v : Point s)
    (hv : ∀ k ∈ T, tangent s k v = 0) (hne : change η n s v ≠ 0) :
    ∃ x : Point s, Interior x ∧
      (∀ k ∈ T, sample k x = sample k (base s)) ∧ price η n x ≠ price η n (base s) := by
  exact chart_move_near (A := {x | Interior x}) (interior_near s) ht v hv hne

theorem hard_point (s n : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ T : Finset ℕ, Short s n T →
      ∃ x : Point s, Interior x ∧
        (∀ k ∈ T, sample k x = sample k (base s)) ∧ price η n x ≠ price η n (base s) := by
  obtain ⟨η,hp,h⟩ := generic_scale s n
  refine ⟨η,hp,fun T ht => ?_⟩
  obtain ⟨v,hv,hv'⟩ := h T ht
  exact chart_move ht.1.le v hv hv'

end ScalarDecision
end
