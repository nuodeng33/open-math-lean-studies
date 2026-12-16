import O4V2Sublevel
import Mathlib.Tactic
/-! §5.1 general compact witness theorem. Necessity uses a tube over the
whole ball, not a generic sequence assumption. Sufficiency uses the
vanishing-order bound even if the optimizer is on many guard walls. -/
open scoped BigOperators Classical Topology
open Set Filter
namespace MAIS.O4.V2.Witness
noncomputable section

variable {E I : Type} [TopologicalSpace E] [Fintype I]
variable (R D L J : E → ℝ) (f : I → E → ℝ) (y : ℝ) (t : ℕ)

def sign (s : Bool) : ℝ := if s then 1 else -1

def penalty (f : I → E → ℝ) (δ : ℝ) (x : E) : ℝ :=
  ∑ i, (min 0 (f i x + δ))^2

def score (s : Bool) (δ : ℝ) (x : E) : ℝ :=
  δ * (sign s * D x) * R x * (y+δ-L x) - penalty f δ x - δ^(2*t+3)*J x

def W (δ : ℝ) : Prop := ∃ (s : Bool) (x : E), 0 ≤ R x ∧ 0 ≤ sign s * D x ∧
    0 < score R D L J f y t s δ x

def M (δ : ℝ) : Prop := ∃ (s : Bool) (x : E), 0 < R x ∧ 0 < sign s * D x ∧
    0 < score R D L J f y t s δ x ∧ IsLocalMax (score R D L J f y t s δ) x

omit [TopologicalSpace E] in
theorem necessary {s : Bool} {x : E} {δ : ℝ}
    (hd : 0 < δ) (hR : 0 ≤ R x) (hD : 0 ≤ sign s * D x) (hJ : 0 ≤ J x)
    (hs : 0 < score R D L J f y t s δ x) :
    0 < R x ∧ 0 < sign s * D x ∧ L x < y+δ := by
  have hp : 0 ≤ penalty f δ x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hj : 0 ≤ δ^(2*t+3)*J x := by positivity
  unfold score at hs
  have hc : 0 < δ * (sign s * D x) * R x * (y+δ-L x) := by linarith
  have ha : 0 ≤ δ * (sign s * D x) * R x := by positivity
  have hb := pos_of_mul_pos_right hc ha
  have he := pos_of_mul_pos_left hc hb.le
  exact ⟨pos_of_mul_pos_right he (mul_nonneg hd.le hD),pos_of_mul_pos_right
    (pos_of_mul_pos_left he hR) hd.le,sub_pos.mp hb⟩

theorem signedMax (hR : Continuous R) (hD : Continuous D) (hL : Continuous L)
    (hJ : Continuous J) (hf : ∀ i, Continuous (f i)) (hn : ∀ x, 0 ≤ J x)
    (hk : IsCompact {x | 0 ≤ R x}) {δ : ℝ} (hd : 0 < δ) :
    W R D L J f y t δ ↔ M R D L J f y t δ := by
  constructor
  · rintro ⟨s,x,hx,hx',hs⟩
    let K := {x | 0 ≤ R x} ∩ {x | 0 ≤ sign s * D x}
    have hd' : Continuous (fun x => sign s * D x) := continuous_const.mul hD
    have hc : IsCompact K := hk.inter_right (isClosed_le continuous_const hd')
    have he : Continuous (score R D L J f y t s δ) := by unfold score penalty; fun_prop
    obtain ⟨z,hz,ho⟩ := hc.exists_isMaxOn ⟨x,hx,hx'⟩ he.continuousOn
    have hsz := hs.trans_le (ho (show x ∈ K from ⟨hx,hx'⟩))
    obtain ⟨a,b,_⟩ := necessary R D L J f y t hd hz.1 hz.2 (hn z) hsz
    exact ⟨s,z,a,b,hsz,ho.isLocalMax (inter_mem
      (hR.continuousAt.eventually ((lt_mem_nhds a).mono (fun _ he => he.le)))
      (hd'.continuousAt.eventually ((lt_mem_nhds b).mono (fun _ he => he.le))))⟩
  · rintro ⟨s,x,a,b,c,_⟩
    exact ⟨s,x,a.le,b.le,c⟩

theorem limits (hR : Continuous R) (hD : Continuous D) (hL : Continuous L)
    (hJ : Continuous J) (hf : ∀ i, Continuous (f i)) (hn : ∀ x, 0 ≤ J x)
    (hk : IsCompact {x | 0 ≤ R x}) (hw : ∃ᶠ δ in 𝓝[>] (0:ℝ), W R D L J f y t δ) :
    ∃ x, 0 ≤ R x ∧ (∀ i, 0 ≤ f i x) ∧ L x ≤ y := by
  by_contra! h
  have hb (s : Bool) : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ x ∈ {x | 0 ≤ R x},
      y+δ < L x ∨ score R D L J f y t s δ x < 0 := by
    refine hk.eventually_forall_of_forall_eventually ?_
    intro x hx
    by_cases hx' : ∀ i, 0 ≤ f i x
    · have hh : Continuous (fun p : ℝ × E => L p.2 - (y+p.1)) := by fun_prop
      have hp : 0 < L x - (y+0) := by simpa using sub_pos.mpr (h x hx hx')
      filter_upwards [hh.continuousAt.eventually (lt_mem_nhds hp)] with z hz
      exact Or.inl (sub_pos.mp hz)
    push_neg at hx'
    obtain ⟨i,hi⟩ := hx'
    have hpen : 0 < penalty f 0 x := by
      apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
      exact ⟨i,Finset.mem_univ _,by rw [add_zero,min_eq_right hi.le]; exact sq_pos_of_ne_zero hi.ne⟩
    have hc : Continuous (fun p : ℝ × E => score R D L J f y t s p.1 p.2) := by
      unfold score penalty; fun_prop
    have hg : score R D L J f y t s 0 x < 0 := by simp [score,hpen]
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hg)] with z hz
    exact Or.inr hz
  obtain ⟨δ,⟨s,x,hx,hx',hs⟩,hd,hb'⟩ := (hw.and_eventually
    ((eventually_mem_nhdsWithin (a:=0) (s:=Ioi (0:ℝ))).and ((eventually_all.mpr hb).filter_mono nhdsWithin_le_nhds))).exists
  exact (hb' s x hx).elim (fun he =>
    (necessary R D L J f y t hd hx hx' (hn x) hs).2.2.not_gt he) hs.not_gt

def Axis (F : ℝ → ℝ) (r : ℕ) : Prop :=
  ∃ (k : ℕ) (C : ℝ → ℝ), k ≤ r ∧ Continuous C ∧ C 0 ≠ 0 ∧ ∀ δ, F δ = δ^k*C δ

theorem Axis.mul {F G : ℝ → ℝ} {a b : ℕ} (hf : Axis F a) (hg : Axis G b) :
    Axis (fun δ => F δ * G δ) (a+b) := by
  obtain ⟨i,f,hi,hf,hf',he⟩ := hf
  obtain ⟨j,g,hj,hg,hg',he'⟩ := hg
  refine ⟨i+j,fun δ => f δ * g δ,Nat.add_le_add hi hj,hf.mul hg,mul_ne_zero hf' hg',?_⟩
  intro δ
  dsimp only
  rw [he,he',pow_add]
  ring

theorem Axis.prod {κ : Type} (s : Finset κ) (F : κ → ℝ → ℝ) (a : ℕ) (h : ∀ i, Axis (F i) a) :
    Axis (fun δ => ∏ i ∈ s, F i δ) (s.card*a) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,fun _ => 1,Nat.zero_le _,continuous_const,one_ne_zero,by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi,Finset.card_insert_of_notMem hi, Nat.succ_mul,add_comm (s.card*a)]
    exact (h i).mul ih

theorem Axis.quad (a b : ℝ) : Axis (fun δ => a+δ^2*b+(δ^2)^2) 4 := by
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b; exact ⟨4,fun _ => 1,le_rfl,continuous_const,one_ne_zero,by intro; ring⟩
    · exact ⟨2,fun δ => b+δ^2,by decide,by fun_prop,by simpa using hb,by intro; ring⟩
  · exact ⟨0,fun δ => a+δ^2*b+(δ^2)^2,by decide,by fun_prop,by simpa using ha,by simp⟩

theorem fromPath (hR : Continuous R) (hJ : Continuous J)
    (p : ℝ → E) (hp : Continuous p) (hr : 0 < R (p 0)) (ha : Axis (D ∘ p) (2*t))
    (hf : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i, 0 ≤ f i (p δ) + δ)
    (hl : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ/2 ≤ y+δ-L (p δ)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), W R D L J f y t δ := by
  obtain ⟨k,C,hk,hC,h0,he⟩ := ha
  obtain ⟨s,hs⟩ : ∃ s, 0 < sign s * C 0 := by
    rcases h0.lt_or_gt with h|h
    · exact ⟨false,by simpa [sign] using h⟩
    · exact ⟨true,by simpa [sign] using h⟩
  let l := 2*t+3-(k+2)
  have hl' : 0 < l := by unfold l; omega
  have hp' : l+(k+2) = 2*t+3 := by unfold l; omega
  have hc : Continuous (fun δ => sign s * C δ * R (p δ)/2 - δ^l * J (p δ)) := by fun_prop
  have hx : 0 < sign s * C 0 * R (p 0)/2 - (0:ℝ)^l * J (p 0) := by
    rw [zero_pow hl'.ne',zero_mul,sub_zero]
    positivity
  have hv : ∀ᶠ δ in 𝓝 (0:ℝ), 0 < sign s * C δ * R (p δ)/2 - δ^l * J (p δ) :=
    hc.continuousAt.eventually (lt_mem_nhds hx)
  have hv' : ∀ᶠ δ in 𝓝 (0:ℝ), 0 < sign s * C δ :=
    (continuous_const.mul hC).continuousAt.eventually (lt_mem_nhds hs)
  filter_upwards [eventually_mem_nhdsWithin, hf, hl, hv.filter_mono nhdsWithin_le_nhds,
    hv'.filter_mono nhdsWithin_le_nhds,
    ((hR.comp hp).continuousAt.eventually (lt_mem_nhds hr)).filter_mono nhdsWithin_le_nhds] with
    δ hd hfi hli hvb hsa hra
  change 0 < δ at hd
  change 0 < R (p δ) at hra
  have he' : sign s * D (p δ) = δ^k * (sign s * C δ) := by
    rw [← Function.comp_apply (f:=D) (g:=p),he]; ring
  have hd' : 0 < sign s * D (p δ) := by rw [he']; positivity
  have hpen : penalty f δ (p δ) = 0 := Finset.sum_eq_zero fun i _ => by rw [min_eq_left (hfi i)]; norm_num
  refine ⟨s,p δ,hra.le,hd'.le,?_⟩
  rw [score,hpen,sub_zero]
  calc
    _ < δ^(k+2) * (sign s * C δ * R (p δ)/2 - δ^l * J (p δ)) :=
      mul_pos (by positivity) hvb
    _ = δ * (sign s * D (p δ)) * R (p δ) * (δ/2) - δ^(2*t+3)*J (p δ) := by
      rw [he',← hp',pow_add,pow_add]; ring
    _ ≤ _ := sub_le_sub (mul_le_mul_of_nonneg_left hli (by positivity)) le_rfl
#print axioms necessary
#print axioms signedMax
#print axioms limits
#print axioms Axis.prod
#print axioms Axis.quad
#print axioms fromPath
end
end MAIS.O4.V2.Witness
