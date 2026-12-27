module

public import LogRank.LocalSlots

/-!
A family of real subspaces admits lower semicontinuous dimension
when every initial vector has a continuously varying lift. No
continuity assumption on the choice of a maximizing subspace.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Paired

open ProductGrowth Filter Topology Module Submodule

variable {X : Type} {V W : Space X} {A B : ℝ → Space X}
    {u v : X → ℝ}

def Lifts (V : Space X) (A : ℝ → Space X) : Prop :=
  ∀ v ∈ V, ∃ z : ℝ → X → ℝ, Continuous z ∧ z 0 = v ∧ ∀ t, z t ∈ A t

theorem Lifts.fixed (V : Space X) : Lifts V (fun _ => V) :=
  fun v hv => ⟨fun _ => v,continuous_const,rfl,fun _ => hv⟩

theorem Lifts.join (ha : Lifts V A) (hb : Lifts W B) :
    Lifts (V ⊔ W) (fun t => A t ⊔ B t) := by
  intro x hx
  obtain ⟨v,hv,w,hw,rfl⟩ := mem_sup.mp hx
  obtain ⟨a,ha,ea,ma⟩ := ha v hv
  obtain ⟨b,hb,eb,mb⟩ := hb w hw
  exact ⟨a+b,ha.add hb,by rw [Pi.add_apply,ea,eb],fun t =>
    mem_sup.mpr ⟨a t,ma t,b t,mb t,rfl⟩⟩

theorem Lifts.product (ha : Lifts V A) (hb : Lifts W B) :
    Lifts (V*W) (fun t => A t * B t) := by
  intro x hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro v hv w hw
    obtain ⟨a,ha,ea,ma⟩ := ha v hv
    obtain ⟨b,hb,eb,mb⟩ := hb w hw
    exact ⟨a*b,ha.mul hb,by rw [Pi.mul_apply,ea,eb],fun t => mul_mem_mul (ma t) (mb t)⟩
  · intro v w hv hw
    obtain ⟨a,ha,ea,ma⟩ := hv
    obtain ⟨b,hb,eb,mb⟩ := hw
    exact ⟨a+b,ha.add hb,by rw [Pi.add_apply,ea,eb],fun t =>
      Submodule.add_mem _ (ma t) (mb t)⟩

def line (u : X → ℝ) := span ℝ {u}

theorem Lifts.moving_line (u v : X → ℝ) :
    Lifts (Paired.line u) (fun t => Paired.line (u + t • v)) := by
  intro w hw
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hw
  exact ⟨fun t => c • (u + t • v),by fun_prop,by simp,fun _ =>
      mem_span_singleton.mpr ⟨_,rfl⟩⟩

variable [Fintype X]

theorem Lifts.lower (ha : Lifts V A) : ∀ᶠ t in 𝓝 (0:ℝ), dim V ≤ dim (A t) := by
  have hf (i) := ha (coords V i) ((finBasis ℝ V i).property)
  choose a h e m using hf
  have hc : Continuous (fun t i => a i t) := continuous_pi h
  have hi : LinearIndependent ℝ (fun i => a i 0) := by
    rw [show (fun i => a i 0) = coords V from funext e]
    exact (finBasis ℝ V).linearIndependent.map' V.subtype (LinearMap.ker_eq_bot.mpr
      V.subtype_injective)
  filter_upwards [(hc.tendsto 0).eventually hi.eventually] with t ht
  have hx : family (fun i => a i t) ≤ A t := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact m i t
  apply le_trans _ (ProductGrowth.mono hx)
  unfold dim family
  rw [finrank_span_eq_card ht,Fintype.card_fin]

theorem Lifts.outside (ha : Lifts V A) (hu : u ∉ V)
    (hb : ∀ᶠ t in 𝓝 (0:ℝ), dim (A t) ≤ dim V) : ∀ᶠ t in 𝓝 (0:ℝ), u ∉ A t := by
  have hv : V < V ⊔ line u := lt_of_le_not_ge le_sup_left fun h =>
    hu (h ((le_sup_right : line u ≤ _) (subset_span (Set.mem_singleton u))))
  have hi : dim V < dim (V ⊔ line u) := Submodule.finrank_strictMono hv
  filter_upwards [(ha.join (Lifts.fixed (line u))).lower,hb] with t ht hb'
  intro hx
  change dim (V ⊔ line u) ≤ dim (A t ⊔ line u) at ht
  rw [sup_eq_left.mpr (show line u ≤ A t from (span_singleton_le_iff_mem _ _).mpr hx)] at ht
  exact hi.not_ge (ht.trans hb')

omit [Fintype X] in
theorem square_from_near (h : ∀ᶠ t : ℝ in 𝓝 0, (u+t • v)^2 ∈ V) : v^2 ∈ V := by
  have hm : ∀ᶠ t : ℝ in 𝓝 0, (u+(-t) • v)^2 ∈ V := by
    have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      have h' : Continuous (fun t : ℝ => -t) := by fun_prop
      simpa only [neg_zero] using (h'.tendsto (0:ℝ))
    exact hn.eventually h
  have h₀ : u^2 ∈ V := by simpa using h.self_of_nhds
  have hn : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t,ht,hp,hq⟩ := (hn.and ((h.and hm).filter_mono nhdsWithin_le_nhds)).exists
  have he : (u+t • v)^2 + (u+(-t) • v)^2 - (2:ℝ) • u^2 = (2*t^2) • v^2 := by
    funext i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.pow_apply,Pi.smul_apply,smul_eq_mul]
    ring
  apply (V.smul_mem_iff (show (2:ℝ)*t^2 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ ht))).mp
  exact he ▸ V.sub_mem (V.add_mem hp hq) (V.smul_mem _ h₀)

omit [Fintype X] in
theorem of_squares (h : ∀ u ∈ V, u^2 ∈ W) : V*V ≤ W := by
  apply Submodule.mul_le.mpr
  intro a ha b hb
  have he : (a+b)^2 - a^2 - b^2 = (2:ℝ) • (a*b) := by
    rw [two_smul]
    ring
  exact (W.smul_mem_iff (show (2:ℝ) ≠ 0 by norm_num)).mp (he ▸
    W.sub_mem (W.sub_mem (h _ (V.add_mem ha hb)) (h _ ha)) (h _ hb))

end LogRank.Paired
