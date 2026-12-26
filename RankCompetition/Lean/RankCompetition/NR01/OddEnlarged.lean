module

public import RankCompetition.NR01.OddDual
public import RankCompetition.NR01.OddTwelveSlice
public import RankCompetition.NR01.Support

/-!
# Enlarging one affine slice

When twelve terms are available the two original affine hulls need not
have complementary dimensions. On one side we take the entire inverse image
of the three-dimensional slack span. The opposite side is left unchanged.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Module Finset
namespace RankCompetition.NR01.Odd

variable {n r : ℕ}

theorem Gon.hull_dim (h : 3 ≤ n) : finrank ℝ (Gon.hull n) = 3 := by
  let j (i : Fin 3) : Fin n := ⟨i.val, by omega⟩
  let x (i : Fin 3) : Gon.hull n := ⟨Gon.column (j i), Gon.column_mem _⟩
  have hx : LinearIndependent ℝ x := by
    rw [Fintype.linearIndependent_iff]
    intro g he
    have hh := congrArg (Gon.hull n).subtype he
    rw [map_sum,map_zero] at hh
    have eq (m : Fin 3) :
        g 0 * slack n (j m) (j 0) + (g 1 * slack n (j m) (j 1) +
          g 2 * slack n (j m) (j 2)) = 0 := by
      have hr := congrFun hh (j m).rev
      simp [Fin.sum_univ_succ] at hr
      change g 0 * Gon.G (j m).rev (j 0) + (g 1 * Gon.G (j m).rev (j 1) +
        g 2 * Gon.G (j m).rev (j 2)) = 0 at hr
      simpa only [← Gon.rev_entry, Fin.rev_rev] using hr
    have hz (i k : Fin 3) (h : incident (j i) (j k)) : slack n (j i) (j k) = 0 :=
      (zero_iff (by omega) _ _).mpr h
    have h2 : g 2 = 0 := by
      have h₀ := eq 0
      rw [hz 0 0 (Or.inl rfl),hz 0 1 (Or.inr (Or.inl rfl)),mul_zero,mul_zero,zero_add,
        zero_add] at h₀
      exact (mul_eq_zero.mp h₀).resolve_right
        (off_positive h (by simp [incident,j])).ne'
    have h0 : g 0 = 0 := by
      have h₁ := eq 1
      rw [hz 1 1 (Or.inl rfl),h2,mul_zero,zero_mul,add_zero,add_zero] at h₁
      exact (mul_eq_zero.mp h₁).resolve_right
        (off_positive h (by simp [incident,j];omega)).ne'
    have h1 : g 1 = 0 := by
      have h₂ := eq 2
      rw [h0,h2,zero_mul,zero_mul,add_zero,zero_add] at h₂
      exact (mul_eq_zero.mp h₂).resolve_right
        (off_positive h (by simp [incident,j])).ne'
    intro i
    fin_cases i <;> assumption
  exact le_antisymm (Gon.rank_bound n) (by simpa using hx.fintype_card_le_finrank)

namespace Pair

variable (p : Pair n r)

def enlarged : Submodule ℝ (Fin r → ℝ) := (Gon.hull n).comap p.image

theorem subset_enlarged : p.space ≤ p.enlarged := fun _ hx => p.image_mem hx

theorem ker_enlarged : p.image.ker ≤ p.enlarged := by
  intro x hx
  change p.image x ∈ Gon.hull n
  rw [LinearMap.mem_ker.mp hx]
  exact Submodule.zero_mem _

theorem enlarged_dim (h3 : 3 ≤ n) :
    finrank ℝ p.enlarged + finrank ℝ p.flip.space = r + 3 := by
  have hl : Gon.hull n ≤ p.image.range := by
    rw [← p.image_space]
    intro z hz
    obtain ⟨x,_,hx⟩ := Submodule.mem_map.mp hz
    exact ⟨x,hx⟩
  have he := dim_map p.enlarged p.image
  have hmap : p.enlarged.map p.image = Gon.hull n :=
    Submodule.map_comap_eq_of_le hl
  rw [hmap, Gon.hull_dim h3, inf_eq_right.mpr p.ker_enlarged] at he
  have hk := p.image.finrank_range_add_finrank_ker
  rw [p.image_rank,finrank_pi,Fintype.card_fin] at hk
  omega

/-- A row relation that holds on the entire inverse image automatically
lies in the row span of the original matrix. -/
theorem row_span_of_kernel {u : Fin r → ℝ}
    (hu : ∀ z ∈ p.image.ker, Slice.weight u z = 0) : u ∈ p.flip.space := by
  by_contra hn
  obtain ⟨f,hf,hzero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  let y : Fin r → ℝ := fun i => f (Pi.single i 1)
  have ev (x : Fin r → ℝ) : Slice.weight x y = f x := by
    rw [Slice.weight_apply]
    calc
      _ = ∑ i, f (Pi.single i (x i)) := by
        apply sum_congr rfl
        intro i _
        have h : Pi.single i (x i) = x i • (Pi.single i 1 : Fin r → ℝ) := by
          rw [← Pi.single_smul]
          simp
        rw [h,map_smul,smul_eq_mul]
      _ = _ := by rw [← map_sum, Finset.univ_sum_single]
  have hy : y ∈ p.image.ker := by
    apply LinearMap.mem_ker.mpr
    funext i
    rw [image_apply, ← Slice.weight_apply, ev]
    have hmem : f (p.U i) ∈ p.flip.space.map f :=
      Submodule.mem_map.mpr ⟨p.U i,p.flip.H_mem i,rfl⟩
    simpa [hzero] using hmem
  exact hf ((ev u).symm.trans (hu y hy))

variable [NeZero n]

def bigDir : Submodule ℝ (Fin r → ℝ) := p.enlarged ⊓ p.mass.ker

theorem big_normalized (h3 : 3 ≤ n) (z : Fin r → ℝ) :
    z - p.base ∈ p.bigDir ↔ z ∈ p.enlarged ∧ p.mass z = 1 := by
  rw [bigDir,Submodule.mem_inf, LinearMap.mem_ker, map_sub,
    p.base_mass h3,sub_eq_zero]
  exact and_congr_left' (p.enlarged.sub_mem_iff_left (p.subset_enlarged p.base_mem))

theorem big_dim (h3 : 3 ≤ n) : finrank ℝ p.bigDir + 1 = finrank ℝ p.enlarged := by
  have ht : p.enlarged.map p.mass = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro z
    exact Submodule.mem_map.mpr ⟨z • p.H 0,
      p.enlarged.smul_mem _ (p.subset_enlarged (p.H_mem _)),by simp [p.mass_H h3]⟩
  have h := dim_map p.enlarged p.mass
  rw [ht,show finrank ℝ (⊤ : Submodule ℝ ℝ) = 1 by simp, add_comm] at h
  exact h

theorem big_no_ray (h3 : 3 ≤ n) : Slice.NoRay p.bigDir := by
  intro z hz hp
  exact p.nonnegative_kernel hp (Gon.nonnegative_zero h3 hz.1 (p.image_nn hp) hz.2)

theorem big_reps (h3 : 3 ≤ n) :
    ∃ e : Fin n ↪ Slice.Points p.bigDir p.base, ∀ j, p.project (e j).val = Gon.root j := by
  have ok (j : Fin n) : Slice.Feasible p.bigDir p.base (p.H j) :=
    ⟨(p.big_normalized h3 _).mpr ⟨p.subset_enlarged (p.H_mem j),p.mass_H h3 j⟩,p.h_nn j⟩
  choose g hg using fun j => Slice.vertex_above (ok j)
  have he (j : Fin n) : p.project (g j).val = Gon.root j := by
    obtain ⟨hm,hh⟩ := (p.big_normalized h3 _).mp (g j).property.1.1
    refine Gon.exposed h3 j hm hh ?_
    intro i hi
    have h0 : p.image (p.H j) i = 0 := by rw [p.image_H, hi]
    rw [image_apply]
    refine sum_eq_zero fun k _ => ?_
    rcases mul_eq_zero.mp (p.image_vanish (p.h_nn j) h0 k) with h | h
    · rw [h,zero_mul]
    · rw [Slice.mem_active.mp (hg j (Slice.mem_active.mpr h)),mul_zero]
  refine ⟨⟨g,?_⟩,he⟩
  intro i j e
  exact Gon.root_inj _ (by rw [←he i,←he j,e])

theorem big_picture (h3 : 3 ≤ n) :
    ∃ M : Slice.Picture n p.bigDir p.base, M.space = p.enlarged ∧ M.mass = p.mass := by
  classical
  obtain ⟨e,he⟩ := p.big_reps h3
  refine ⟨{
    space := p.enlarged
    mass := p.mass
    proj := p.project
    dir := fun _ => Iff.rfl
    mem := fun x => ((p.big_normalized h3 _).mp x.property.1.1).1
    norm := fun x => ((p.big_normalized h3 _).mp x.property.1.1).2
    marks := univ.image e
    count := by rw [card_image_of_injective _ e.injective,card_univ,Fintype.card_fin]
    root := ?_
    inj := ?_
  },rfl,rfl⟩
  · intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    rw [he, Gon.is_root]
  · intro x hx y hy eq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact congrArg e (Gon.root_inj _ ((he i).symm.trans (eq.trans (he j))))

theorem opposite_big (h3 : 3 ≤ n) {u : Fin r → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hm : ∀ z ∈ p.enlarged, Slice.weight u z = p.mass z) :
    ∃ x : Slice.Points p.flip.dir p.flip.base, Slice.active u ⊆ Slice.active x.val := by
  have hmem : u ∈ p.flip.space := p.row_span_of_kernel fun z hz => by
    rw [hm z (p.ker_enlarged hz), mass, LinearMap.comp_apply,LinearMap.mem_ker.mp hz,map_zero]
  have hi : p.flip.image u = fun _ => 1 := by
    funext j
    rw [image_apply,← p.mass_H h3 j,← hm _ (p.subset_enlarged (p.H_mem j)),
      Slice.weight_apply]
    exact sum_congr rfl fun k _ => mul_comm (p.H j k) (u k)
  have hp : 0 < p.flip.mass u := by
    rw [mass,LinearMap.comp_apply,hi]
    change 0 < (Gon.beta n * (1 + 1) + cos (theta n) * (1 + 1)) /
      (2 * cos (theta n) * (Gon.beta n + cos (theta n)))
    have hc := Gon.cos_pos h3
    have hb := Gon.beta_pos h3
    positivity
  let y := (p.flip.mass u)⁻¹ • u
  have hy : Slice.Feasible p.flip.dir p.flip.base y :=
    ⟨(p.flip.normalized h3 _).mpr ⟨p.flip.space.smul_mem _ hmem,by simp [y,hp.ne']⟩,
      fun i => mul_nonneg (inv_nonneg.mpr hp.le) (hu i)⟩
  obtain ⟨x,hx⟩ := Slice.vertex_above hy
  exact ⟨x,fun i h => hx (Slice.mem_active.mpr (by simp [y,Slice.mem_active.mp h]))⟩

end Pair
end RankCompetition.NR01.Odd
