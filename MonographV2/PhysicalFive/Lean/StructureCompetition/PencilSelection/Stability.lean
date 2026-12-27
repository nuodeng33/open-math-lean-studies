module

public import StructureCompetition.PencilSelection.Sequence

/-!
# Stable projections and one new pivot

A space can be tracked by a projection continuous along all
coefficientwise convergent polynomial inputs. Adding one column
independent at the limit provides both a new projection and a
continuous coordinate for this column. No degree bound on linear
combinations, or a priori coefficient bound, is needed.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

abbrev PolyEnd := ℝ[X] →ₗ[ℝ] ℝ[X]
abbrev PolyRow := ℝ[X] →ₗ[ℝ] ℝ

def Projects (S : Reg) (A : PolyEnd) : Prop :=
  (∀ f, A f ∈ S) ∧ ∀ f ∈ S, A f = f

def Stable (U : ℕ → Reg) (S : Reg) : Prop :=
  ∃ (A : ℕ → PolyEnd) (B : PolyEnd), (∀ᶠ n in atTop, Projects (U n) (A n)) ∧
    Projects S B ∧ ∀ {p f}, CoeffLimit p f → CoeffLimit (fun n => A n (p n)) (B f)

def dualRow (A : PolyEnd) (p : ℝ[X]) (j : ℕ) : PolyRow :=
  ((p-A p).coeff j)⁻¹ • (lcoeff ℝ j).comp (LinearMap.id-A)

def DualTo (S : Reg) (p : ℝ[X]) (l : PolyRow) : Prop :=
  l p = 1 ∧ ∀ f ∈ S, l f = 0

def nextProjection (A : PolyEnd) (p : ℝ[X]) (l : PolyRow) : PolyEnd :=
  A+l.smulRight (p-A p)

variable {U V : ℕ → Reg} {S : Reg} {p q : ℕ → ℝ[X]} {f g : ℝ[X]}
  {A : PolyEnd} {l : PolyRow} {j : ℕ}

lemma dualRow_apply (A : PolyEnd) (f : ℝ[X]) (j : ℕ) (g : ℝ[X]) :
    dualRow A f j g = ((f-A f).coeff j)⁻¹ * (g-A g).coeff j := by
  simp only [dualRow,LinearMap.smul_apply,LinearMap.comp_apply,lcoeff_apply,
    LinearMap.sub_apply,LinearMap.id_apply,smul_eq_mul]

lemma dualRow_works (h : Projects S A) (he : (f-A f).coeff j ≠ 0) :
    DualTo S f (dualRow A f j) := by
  refine ⟨by rw [dualRow_apply,inv_mul_cancel₀ he],?_⟩
  intro g hg
  simp [dualRow_apply,h.2 g hg]

lemma DualTo.notMem (h : DualTo S f l) : f ∉ S := by
  intro hf
  exact one_ne_zero (h.1.symm.trans (h.2 _ hf))

lemma DualTo.remove (h : DualTo S f l) (hg : g ∈ augment S f) : g-l g • f ∈ S := by
  obtain ⟨z,hz,a,rfl⟩ := mem_augment.mp hg
  rw [map_add,map_smul,h.2 z hz,h.1,smul_eq_mul,mul_one,zero_add,add_sub_cancel_right]
  exact hz

lemma Projects.next (h : Projects S A) (hl : DualTo S f l) :
    Projects (augment S f) (nextProjection A f l) := by
  constructor
  · intro x
    exact (augment S f).add_mem (old_mem (h.1 x))
      ((augment S f).smul_mem _ ((augment S f).sub_mem (new_mem _ _) (old_mem (h.1 _))))
  · intro x hx
    have he := h.2 _ (hl.remove hx)
    rw [map_sub,map_smul] at he
    rw [nextProjection,LinearMap.add_apply,LinearMap.smulRight_apply,smul_sub]
    rw [show A x + (l x • f-l x • A f) = A x-l x • A f+l x • f by abel,
      he,sub_add_cancel]

theorem stable_bot : Stable (fun _ => ⊥) ⊥ := by
  have h : Projects ⊥ 0 := by simp [Projects]
  exact ⟨fun _ => 0,0,Eventually.of_forall fun _ => h,h,fun _ => limit_const 0⟩

theorem Stable.congr (h : Stable U S) (he : U =ᶠ[atTop] V) : Stable V S := by
  obtain ⟨A,B,ha,hb,hc⟩ := h
  refine ⟨A,B,?_,hb,hc⟩
  filter_upwards [ha,he] with n hn he
  exact he ▸ hn

theorem Stable.closed (h : Stable U S) (hf : Approaches U f) : f ∈ S := by
  obtain ⟨p,hp,hx⟩ := hf
  obtain ⟨A,B,ha,hb,hc⟩ := h
  have he : (fun n => A n (p n)) =ᶠ[atTop] p := by
    filter_upwards [ha,hx] with n hn hm
    exact hn.2 _ hm
  exact ((hc hp).congr he |>.unique hp) ▸ hb.1 f

theorem Stable.approach (h : Stable U S) (hf : f ∈ S) : Approaches U f := by
  obtain ⟨A,B,ha,hb,hc⟩ := h
  exact ⟨_,by simpa only [hb.2 _ hf] using hc (limit_const f),
    ha.mono fun _ hn => hn.1 _⟩

theorem Stable.dual (h : Stable U S) (hp : CoeffLimit p f) (hne : f ∉ S) :
    ∃ (r : ℕ → PolyRow) (l : PolyRow),
      (∀ᶠ n in atTop, DualTo (U n) (p n) (r n)) ∧ DualTo S f l ∧
      ∀ {q g}, CoeffLimit q g → Tendsto (fun n => r n (q n)) atTop (𝓝 (l g)) := by
  obtain ⟨A,B,ha,hb,hc⟩ := h
  have nz : ¬∀ j : ℕ, (f-B f).coeff j = 0 := by
    intro hz
    have he : f-B f = 0 := by ext j; rw [hz,coeff_zero]
    exact hne ((sub_eq_zero.mp he).symm ▸ hb.1 f)
  obtain ⟨j,hj⟩ := not_forall.mp nz
  have ht := (hp.sub (hc hp)) j
  refine ⟨fun n => dualRow (A n) (p n) j,dualRow B f j,?_,dualRow_works hb hj,?_⟩
  · filter_upwards [ha,ht.eventually_ne hj] with n hn he
    exact dualRow_works hn he
  · intro q g hq
    simp only [dualRow_apply]
    exact (ht.inv₀ hj).mul ((hq.sub (hc hq)) j)

theorem Stable.fresh (h : Stable U S) (hp : CoeffLimit p f) (hne : f ∉ S) :
    ∀ᶠ n in atTop, p n ∉ U n := by
  obtain ⟨_,_,hr,_,_⟩ := h.dual hp hne
  exact hr.mono fun _ hx => hx.notMem

theorem Stable.extend (h : Stable U S) (hp : CoeffLimit p f) (hne : f ∉ S) :
    Stable (fun n => augment (U n) (p n)) (augment S f) := by
  obtain ⟨r,l,hr,hl,ht⟩ := h.dual hp hne
  obtain ⟨A,B,ha,hb,hc⟩ := h
  refine ⟨fun n => nextProjection (A n) (p n) (r n),nextProjection B f l,
    ?_,hb.next hl,?_⟩
  · filter_upwards [ha,hr] with n hn he
    exact hn.next he
  · intro q g hq
    exact (hc hq).add ((hp.sub (hc hp)).smul (ht hq))

end
end StructureCompetition.PencilSelection
