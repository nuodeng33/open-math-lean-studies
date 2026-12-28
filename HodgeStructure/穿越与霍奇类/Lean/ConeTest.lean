import RootPassage
import Mathlib.Topology.Homotopy.Contractible

/-!
The same radial formula contracts every sublevel of either cost. This is
a contraction in the total space; it does not fix the input coordinate.
-/
noncomputable section
open scoped unitInterval
open RootPassage Set Filter Topology
open scoped Classical

namespace ConeTest

def total (n : ℕ) (p : ℂ → ℂ) (b : ℝ) :=
  {u : ℂ × ℂ | cost n p u.1 u.2 ≤ b}

def scaled (n : ℕ) (a : ℝ) (u : ℂ × ℂ) : ℂ × ℂ :=
  ((a : ℂ)^n * u.1, (a : ℂ)*u.2)

def Rule (p : ℂ → ℂ) : Prop :=
  p 0 = 0 ∧ ∀ (r : ℝ), 0 ≤ r → ∀ w, p (r*w) = (r:ℂ)^2*p w

theorem turn_rule : Rule turn := ⟨by simp [turn], fun r _ w => mul_pow _ _ _⟩

theorem flat_rule : Rule flat := by
  refine ⟨by simp [flat], ?_⟩
  intro r hr w
  simp only [flat,norm_mul,Complex.norm_of_nonneg hr,Complex.ofReal_mul,mul_pow]

theorem scale_cost {p : ℂ → ℂ} (hp : Rule p) (n : ℕ)
    {a : ℝ} (ha : 0 ≤ a) (u : ℂ × ℂ) :
    cost n p (scaled n a u).1 (scaled n a u).2 =
      a^(n*2) * cost n p u.1 u.2 := by
  have h := hp.2 (a^n) (pow_nonneg ha n) u.1
  rw [Complex.ofReal_pow] at h
  simp only [scaled,cost,h,mul_pow]
  rw [pow_mul (a:ℂ),← mul_sub,norm_mul,norm_pow,norm_pow,Complex.norm_of_nonneg ha,pow_mul a]

theorem keeps {p : ℂ → ℂ} (hp : Rule p) {n : ℕ} {b a : ℝ}
    (ha : 0 ≤ a) (hl : a ≤ 1) {u : ℂ × ℂ} (hu : u ∈ total n p b) :
    scaled n a u ∈ total n p b := by
  change cost n p _ _ ≤ b
  rw [scale_cost hp n ha]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ha hl)).trans hu

def shrink {p : ℂ → ℂ} (hp : Rule p) (n : ℕ) (b : ℝ) :
    I × (total n p b) → (total n p b) :=
  fun u => ⟨scaled n (1 - (u.1 : ℝ)) u.2.val,
    keeps hp (sub_nonneg.mpr u.1.property.2)
      (sub_le_self _ u.1.property.1) u.2.property⟩

theorem shrink_continuous {p : ℂ → ℂ} (hp : Rule p) (n : ℕ) (b : ℝ) :
    Continuous (shrink hp n b) := by
  apply Continuous.subtype_mk
  unfold scaled
  fun_prop

theorem contractible {p : ℂ → ℂ} (hp : Rule p) {n : ℕ} (hn : 0 < n)
    {b : ℝ} (hb : 0 ≤ b) : ContractibleSpace (total n p b) := by
  have h0 : (0,0) ∈ total n p b := by
    change cost n p 0 0 ≤ b
    simpa [cost,hp.1,zero_pow (Nat.mul_pos hn (by decide : 0<2)).ne'] using hb
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨(0,0),h0⟩,⟨⟨shrink hp n b,shrink_continuous hp n b⟩,?_,?_⟩⟩
  · intro x
    apply Subtype.ext
    simp [shrink,scaled]
  · intro x
    apply Subtype.ext
    simp [shrink,scaled,zero_pow hn.ne']

/-- Each input slice is rotation-isometric. Both total sublevels are
contractible at every tolerance. The numbers of required simultaneous
outputs can still be arbitrarily far apart. -/
theorem same_total_different_choices {n : ℕ} (hn : 0 < n) :
    (∀ w, ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ z, cost n turn w (a*z)^2 = cost n flat w z ^ 2) ∧
    ∀ b : ℝ, 0 ≤ b →
      ContractibleSpace (total n flat b) ∧ ContractibleSpace (total n turn b) ∧
      FitsSquared n flat b 1 ∧ ∀ m, (FitsSquared n turn b m ↔ n ≤ m) := by
  obtain ⟨hs,ht⟩ := four_coordinates hn
  exact ⟨hs,fun b hb => ⟨contractible flat_rule hn hb,contractible turn_rule hn hb,ht b hb⟩⟩


variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem stable_transport {A : X → Finset ℂ} (ha : Stable A) {g : X × ℂ → ℂ}
    (hg : Continuous g) : Stable (fun x => (A x).image (fun z => g (x,z))) := by
  constructor
  · intro U hU
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro x ⟨v,hv,hu⟩
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
    have h : g ⁻¹' U ∈ 𝓝 (x,z) := (hU.preimage hg).mem_nhds hu
    obtain ⟨V,W,hV,hx,hW,hw,hsub⟩ := mem_nhds_prod_iff'.mp h
    have he := (ha.hit W hW).mem_nhds (show ∃ z ∈ A x, z ∈ W from ⟨z,hz,hw⟩)
    filter_upwards [hV.mem_nhds hx,he] with t ht hh
    obtain ⟨y,hy,hyW⟩ := hh
    exact ⟨_,Finset.mem_image_of_mem _ hy,hsub (show (t,y) ∈ V ×ˢ W from ⟨ht,hyW⟩)⟩
  · intro U hU
    refine isOpen_iff_mem_nhds.mpr ?_
    intro x hx
    have hi : ∀ z ∈ A x, ∃ V W, IsOpen V ∧ x ∈ V ∧ IsOpen W ∧ z ∈ W ∧
        V ×ˢ W ⊆ g ⁻¹' U := by
      intro z hz
      exact mem_nhds_prod_iff'.mp ((hU.preimage hg).mem_nhds
        (show g (x,z) ∈ U from hx _ (Finset.mem_image_of_mem _ hz)))
    choose! V W hV hx' hW hz hsub using hi
    have h₁ : ∀ᶠ t in 𝓝 x, ∀ z ∈ A x, t ∈ V z :=
      (eventually_all_finite (A x).finite_toSet).mpr fun z h => (hV z h).mem_nhds (hx' z h)
    let L := ⋃ z ∈ A x, W z
    have hL : IsOpen L := isOpen_biUnion fun z h => hW z h
    have h₂ : ∀ᶠ t in 𝓝 x, ∀ v ∈ A t, v ∈ L :=
      (ha.stay L hL).mem_nhds (show ∀ v ∈ A x, v ∈ L from fun v h =>
        mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨h,hz v h⟩⟩)
    filter_upwards [h₁,h₂] with t ht hl
    intro b hb
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z,hz'⟩ := mem_iUnion.mp (hl v hv)
    obtain ⟨h,hv'⟩ := mem_iUnion.mp hz'
    exact hsub z h (show (t,v) ∈ V z ×ˢ W z from ⟨ht z h,hv'⟩)

/-- A test parameter may be an interval of budgets or an arbitrary space.
A cap on cardinality is charged only at the marked parameters. -/
def Serves (k : ℕ) (P : X → ℂ) (price : Y → ℝ) (marked : Y → Prop) (m : ℕ) : Prop :=
  ∃ A : X × Y → Finset ℂ, HausdorffContinuous A ∧ (∀ u, (A u).Nonempty) ∧
    (∀ u, ∀ z ∈ A u, ‖z ^ k - P u.1‖ ≤ price u.2) ∧
    (∀ u, marked u.2 → (A u).card ≤ m)

def radial (k : ℕ) (P : X → ℂ) (u : X × I) := ((u.2 : ℝ) : ℂ)^k * P u.1

omit [TopologicalSpace X] in
theorem radial_price (k : ℕ) (P : X → ℂ) (x : X) (r : I) (z : ℂ) :
    ‖(((r : ℝ) : ℂ)*z)^k - radial k P (x,r)‖ = (r : ℝ)^k * ‖z^k-P x‖ := by
  unfold radial
  rw [mul_pow,← mul_sub,norm_mul,norm_pow,Complex.norm_of_nonneg r.property.1]

theorem serves_iff (k : ℕ) (P : X → ℂ) (price : Y → ℝ) (marked : Y → Prop) (m : ℕ) :
    Serves k (radial k P) price marked m ↔ Serves k P price marked m := by
  constructor
  · rintro ⟨A,hA,hne,hcost,hcap⟩
    let f : X × Y → (X × I) × Y := fun u => ((u.1,1),u.2)
    have hf : Continuous f := by unfold f; fun_prop
    have h := ((stable_iff_hausdorff hne).mpr hA).comp hf
    refine ⟨fun u => A (f u),(stable_iff_hausdorff (fun u => hne (f u))).mp h,
      fun u => hne _,?_,fun u => hcap (f u)⟩
    intro u z hz
    simpa [radial,f] using hcost (f u) z hz
  · rintro ⟨A,hA,hne,hcost,hcap⟩
    let f : (X × I) × Y → X × Y := fun u => (u.1.1,u.2)
    let g : ((X × I) × Y) × ℂ → ℂ := fun v => ((v.1.1.2 : ℝ) : ℂ) * v.2
    let C := fun u => (A (f u)).image (fun z => g (u,z))
    have hf : Continuous f := by unfold f; fun_prop
    have hg : Continuous g := by unfold g; fun_prop
    have h : Stable C := stable_transport (((stable_iff_hausdorff hne).mpr hA).comp hf) hg
    have e : ∀ u, (C u).Nonempty := fun u => Finset.image_nonempty.mpr (hne (f u))
    refine ⟨C,(stable_iff_hausdorff e).mp h,e,?_,?_⟩
    · rintro ⟨⟨x,r⟩,y⟩ z hz
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
      change ‖(((r : ℝ) : ℂ)*w)^k - radial k P (x,r)‖ ≤ price y
      rw [radial_price]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ r.property.1 r.property.2)).trans (hcost (x,y) w hw)
    · intro u hu
      exact Finset.card_image_le.trans (hcap (f u) hu)

def five (k : ℕ) (P : ℂ → ℂ) (b : ℝ) :=
  {q : (ℂ × I) × ℂ | ‖q.2 ^ k - radial k P q.1‖ ≤ b}

def fade (t : I) : I := ⟨max 0 (1 - 2 * (t : ℝ)),le_max_left _ _,
  max_le zero_le_one (by linarith [t.property.1])⟩

def sweep (t : I) (q : (ℂ × I) × ℂ) : (ℂ × I) × ℂ :=
  (((min 1 (2-2*(t:ℝ)) : ℝ) * q.1.1,fade t * q.1.2), ((fade t : ℝ) : ℂ) * q.2)

theorem sweep_bound {k : ℕ} (hk : 0 < k) (P : ℂ → ℂ)
    (t : I) (q : (ℂ × I) × ℂ) :
    ‖(sweep t q).2 ^ k - radial k P (sweep t q).1‖ ≤ ‖q.2^k - radial k P q.1‖ := by
  by_cases h : (t:ℝ) ≤ 1/2
  · have he : min 1 (2-2*(t:ℝ)) = 1 := min_eq_left (by linarith)
    have e : radial k P (sweep t q).1 = ((fade t : ℝ) : ℂ)^k * radial k P q.1 := by
      have hh : ((fade t * q.1.2 : I) : ℝ) = (fade t : ℝ) * (q.1.2 : ℝ) := rfl
      simp only [sweep,radial,he,Complex.ofReal_one,one_mul,hh,
        Complex.ofReal_mul,mul_pow,mul_assoc]
    rw [e]
    change ‖(((fade t : ℝ) : ℂ) * q.2)^k - _‖ ≤ _
    rw [mul_pow,← mul_sub,norm_mul,norm_pow,Complex.norm_of_nonneg (fade t).property.1]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (fade t).property.1 (fade t).property.2)
  · have hf : fade t = 0 := Subtype.ext (max_eq_left (by linarith : 1-2*(t:ℝ) ≤ 0))
    simp [sweep,radial,hf,zero_pow hk.ne',norm_nonneg]

theorem five_contractible {k : ℕ} (hk : 0 < k) (P : ℂ → ℂ)
    {b : ℝ} (hb : 0 ≤ b) : ContractibleSpace (five k P b) := by
  have h0 : ((0,0),0) ∈ five k P b := by
    change ‖(0:ℂ)^k - radial k P (0,0)‖ ≤ b
    simpa [radial,zero_pow hk.ne'] using hb
  rw [contractible_iff_id_nullhomotopic]
  let f : I × five k P b → five k P b :=
    fun y => ⟨sweep y.1 y.2.val,(sweep_bound hk P y.1 y.2.val).trans y.2.property⟩
  have hc : Continuous f := by
    have hfade : Continuous fade := by apply Continuous.subtype_mk; fun_prop
    apply Continuous.subtype_mk
    unfold sweep
    fun_prop
  refine ⟨⟨((0,0),0),h0⟩,⟨⟨f,hc⟩,?_,?_⟩⟩
  · intro x
    have ht : fade 0 = 1 := by ext; norm_num [fade]
    apply Subtype.ext
    norm_num [f,sweep,ht]
  · intro x
    have ht : fade 1 = 0 := by ext; norm_num [fade]
    apply Subtype.ext
    norm_num [f,sweep,ht]

end ConeTest
