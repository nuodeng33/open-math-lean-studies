module

public import ARealIndex.SphereEndResult
public import AEndWinding.CirclePath
public import Mathlib.Data.Finset.Sort

@[expose] public section
namespace MultiplicationBudget.AEndWinding
open Set unitInterval
open MultiplicationBudget.ARealIndex.Sphere
noncomputable section

def anglePeriodPoint (θ₀ r : ℝ) := circlePoint (θ₀+2*Real.pi*r)

theorem periodPoint_inj (θ₀ : ℝ) : InjOn (anglePeriodPoint θ₀) (Ico 0 1) := by
  intro a ha b hb hab
  have he : Circle.exp (θ₀+2*Real.pi*a)=Circle.exp (θ₀+2*Real.pi*b) :=
    point_eq_exp _ _ hab
  obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp he
  have hπ : 0<2*Real.pi := by positivity
  have heq : a=b+(k:ℝ) := by
    apply mul_left_cancel₀ hπ.ne'
    nlinarith only [hk]
  have hkl : -1<(k:ℝ) := by linarith [ha.1,hb.2]
  have hku : (k:ℝ)<1 := by linarith [ha.2,hb.1]
  have hki : k=0 := by
    have h1 : (-1:ℤ)<k := by exact_mod_cast hkl
    have h2 : k<1 := by exact_mod_cast hku
    omega
  simpa [hki] using heq

theorem periodPoint_surj (θ₀ : ℝ) (v : ℝ × ℝ) (hv : v∈unitCircle) :
    ∃ r∈Ico 0 1, anglePeriodPoint θ₀ r=v := by
  obtain ⟨φ,hφ⟩ := angle_of_unit v hv
  let q := (φ-θ₀)/(2*Real.pi)
  let k := ⌊q⌋
  let r := q-(k:ℝ)
  have hπ : 0<2*Real.pi := by positivity
  have hr : r∈Ico 0 1 := by
    refine ⟨sub_nonneg.mpr (Int.floor_le _),?_⟩
    have H := Int.lt_floor_add_one q
    change q-(⌊q⌋:ℝ)<1
    linarith
  refine ⟨r,hr,?_⟩
  have he : φ = (θ₀+2*Real.pi*r)+(k:ℝ)*(2*Real.pi) := by
    unfold r q
    field_simp
    ring
  rw [←hφ,he]
  unfold anglePeriodPoint circlePoint
  have hc := Real.cos_periodic.int_mul k (θ₀+2*Real.pi*r)
  have hs := Real.sin_periodic.int_mul k (θ₀+2*Real.pi*r)
  exact Prod.ext hc.symm hs.symm

theorem unit_circle_roots_to_period (f : (ℝ × ℝ) → ℝ) (θ₀ : ℝ)
    (hseam : f (circlePoint θ₀)≠0) :
    ({r : ℝ | r∈Ioo (0:ℝ) 1 ∧ f (anglePeriodPoint θ₀ r)=0}:Set ℝ).ncard=
      ({v : ℝ × ℝ | v∈unitCircle ∧ f v=0}:Set (ℝ × ℝ)).ncard := by
  let Z : Set ℝ := {r | r∈Ioo (0:ℝ) 1 ∧ f (anglePeriodPoint θ₀ r)=0}
  have hinj : InjOn (anglePeriodPoint θ₀) Z :=
    (periodPoint_inj θ₀).mono (fun r hr => Ioo_subset_Ico_self hr.1)
  have he : anglePeriodPoint θ₀ '' Z = {v : ℝ × ℝ | v∈unitCircle ∧ f v=0} := by
    ext v
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact ⟨circlePoint_mem _,hr.2⟩
    · rintro ⟨hv,hzero⟩
      obtain ⟨r,hr,hrv⟩ := periodPoint_surj θ₀ v hv
      have hr0 : r≠0 := by
        intro h0
        rw [h0] at hrv
        simp [anglePeriodPoint] at hrv
        exact hseam (by rwa [hrv])
      exact ⟨r,⟨⟨lt_of_le_of_ne hr.1 hr0.symm,hr.2⟩,by rwa [hrv]⟩,hrv⟩
  rw [←he]
  exact (hinj.ncard_image).symm

theorem four_ordered_of_ncard (A : ℝ → ℝ)
    (hcard : ({r : ℝ | r∈Ioo (0:ℝ) 1 ∧ A r=0}:Set ℝ).ncard=4)
    (hA0 : A 0≠0) (hA1 : A 1≠0) :
    ∃ a b c e : ℝ, 0<a ∧ a<b ∧ b<c ∧ c<e ∧ e<1 ∧
      ∀ r∈Icc (0:ℝ) 1, A r=0 ↔ r=a ∨ r=b ∨ r=c ∨ r=e := by
  classical
  let Z := {r : ℝ | r∈Ioo (0:ℝ) 1 ∧ A r=0}
  have hZ : Z.Finite := Set.finite_of_ncard_ne_zero (by rw [show Z.ncard=4 from hcard]; decide)
  let s := hZ.toFinset
  have hs : s.card=4 := by
    rw [←Set.ncard_eq_toFinset_card Z hZ]
    exact hcard
  let p := s.orderEmbOfFin hs
  have hm (i : Fin 4) : p i∈Z := hZ.mem_toFinset.mp (s.orderEmbOfFin_mem hs i)
  have hr : Set.range p=Z := by rw [Finset.range_orderEmbOfFin]; exact hZ.coe_toFinset
  refine ⟨p 0,p 1,p 2,p 3,(hm 0).1.1,p.strictMono (by decide),p.strictMono (by decide),
    p.strictMono (by decide),(hm 3).1.2,?_⟩
  intro r hr'
  constructor
  · intro hz
    have hr0 : r≠0 := fun he=>hA0 (he ▸ hz)
    have hr1 : r≠1 := fun he=>hA1 (he ▸ hz)
    have hh : r∈Z := ⟨⟨lt_of_le_of_ne hr'.1 hr0.symm,lt_of_le_of_ne hr'.2 hr1⟩,hz⟩
    rw [←hr] at hh
    obtain ⟨i,rfl⟩ := hh
    fin_cases i <;> simp
  · rintro (rfl|rfl|rfl|rfl)
    · exact (hm 0).2
    · exact (hm 1).2
    · exact (hm 2).2
    · exact (hm 3).2

end
end MultiplicationBudget.AEndWinding
