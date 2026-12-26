module

public import RankCompetition.NR01.TransferFibers

/-! Two opposite translates give two nonalternating words. The
ordered pairs of letters distinguish all positions in the set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer.Fibers
open RankCompetition.NR01.Odd Odd.Gon

variable {I J : Type*} [Fintype I] [Fintype J] {n : ℕ}
  {A : Map n I} {B : Map n J} {f : Fin n → ℝ} {W : Finset (Fin n)}
  {g k : Fin n → Fin n → ℝ}

lemma Model.word (h : Model g f W) (hn : 3 ≤ n) : Runs.Nonalternating W g := by
  refine nonalternating_functions hn (fun i hi => (h i hi).1) ?_ ?_
  · intro i hi
    apply (h i hi).2.2
    change G i i.rev = 0
    rw [← rev_entry]
    simp [(incident_angles i.rev i.rev).2]
  intro i hi j hj
  apply wave_columns _ hn
  simpa using (hull n).sub_mem (h i hi).2.1 (h j hj).2.1

variable [NeZero n]

lemma wave_mass {y} (hn : 3 ≤ n) (hy : y ∈ hull n) (hp : ∀ i, 0 ≤ y i)
    (hne : y ≠ 0) : 0 < mass n y := by
  have h₁ := beta_pos hn
  have h₂ := Gon.cos_pos hn
  have hh : 0 ≤ mass n y := by
    simp only [mass,LinearMap.coe_mk,AddHom.coe_mk]
    exact div_nonneg (add_nonneg (mul_nonneg h₁.le (add_nonneg (hp _) (hp _)))
      (mul_nonneg h₂.le (add_nonneg (hp _) (hp _)))) (by positivity)
  exact hh.lt_of_ne fun he => hne (nonnegative_zero hn hy hp he.symm)

lemma wave_projection {y} (hn : 3 ≤ n) (hy : y ∈ hull n) (hp : ∀ i, 0 ≤ y i)
    (hne : y ≠ 0) {i : Fin n} (hz : ∀ j, column i j = 0 → y j = 0) :
    (mass n y)⁻¹ • y = column i := by
  let z := (mass n y)⁻¹ • y
  have hu := wave_mass hn hy hp hne
  have he : z ∈ hull n := (hull n).smul_mem _ hy
  have hm : mass n z = 1 := by unfold z; rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hu.ne']
  have ht := exposed hn i he hm (fun j hj => by simp [z,hz j hj])
  change z = column i
  ext j
  rw [coordinates hn he,coordinates hn (column_mem _),hm,ht,mass_column hn,point_column hn]

lemma Model.pair (hg : Model g f W) (hk : Model k (-f) W) (hn : 3 ≤ n)
    (hf : f ∉ hull n) (i) (hi : i ∈ W) :
    (mass n (g i + k i))⁻¹ • (g i + k i) = column i.rev := by
  obtain ⟨hp,hu,hz⟩ := hg i hi
  obtain ⟨hq,hv,ht⟩ := hk i hi
  refine wave_projection hn ?_ (fun _ => add_nonneg (hp _) (hq _)) ?_
    (fun j hj => by simp [hz j hj,ht j hj])
  · rw [sub_neg_eq_add] at hv
    have he := (hull n).add_mem hu hv
    rwa [show g i - f + (k i + f) = g i + k i by abel] at he
  intro he
  have hg₀ : g i = 0 := by
    ext j
    exact ((add_eq_zero_iff_of_nonneg (hp j) (hq j)).mp (congrFun he j)).1
  rw [hg₀,zero_sub] at hu
  exact hf ((hull n).neg_mem_iff.mp hu)

theorem pair_count (hn : 3 ≤ n) (hf : f ∉ hull n) (ha : Positive A) (hb : Positive B)
    (hc : Component A f W) (hd : Component B (-f) W) :
    (W.card : ℝ) ≤ 2*goldenRatio^(Fintype.card I) + 2*goldenRatio^(Fintype.card J) := by
  obtain ⟨g,hg,hl⟩ := hc.choose ha
  obtain ⟨k,hk,hr⟩ := hd.choose hb
  have hi (i) (hi : i ∈ W) (j) (hj : j ∈ W) (he : g i = g j) (hu : k i = k j) : i = j := by
    have ht := hg.pair hk hn hf i hi
    rw [he,hu,hg.pair hk hn hf j hj] at ht
    have hh := congrArg (point n) ht
    rw [point_column hn,point_column hn] at hh
    have he' := congrArg Fin.rev (root_inj n hh)
    simpa using he'.symm
  have hw := Runs.bound (hg.word hn) (hk.word hn) hi
  have he : (W.card : ℝ) ≤ 2*((W.image g).card : ℝ) + 2*((W.image k).card : ℝ) := by
    exact_mod_cast hw
  linarith

end RankCompetition.NR01.Transfer.Fibers
