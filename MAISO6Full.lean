module

public import MAISO6Bundle

@[expose] public section

/-! H ≥ p³ suffices to extend the same covered core to each output,
using disjoint fresh rows. The resulting full product has every local
negative moment of order strictly below one. -/
namespace MAIS.O6
noncomputable section
open MAIS.O6Noncancelling MeasureTheory Filter Metric Set Topology
open scoped ENNReal
variable {p n : ℕ} {J : Type} [Fintype J] {α δ : ℝ}
  (μ : Measure (Params J p)) [μ.IsAddHaarMeasure] {x : Params J p}

theorem fill_blocks (ha : 0 < α) (ha' : α < 1) (hd : 0 < δ)
    {m : ℕ} (h : n + m = p^2)
    {r : Bundle J n p} {c : Cols n p}
    (hc : Function.Injective c) (hr : ∀ i, Function.Injective (r i))
    (F : Fin m × Fin p ↪ J) (hf : ∀ a i, F a ∉ range (r i))
    (hz : ∀ i, ∀ᶠ w in 𝓝 x, Separated δ (keyed (r i) w))
    (hm : LocalMoment μ x (mass α r c)) :
    ∃ (s : Bundle J (p^2) p) (b : Cols (p^2) p), Function.Bijective b ∧
      (∀ i, Function.Injective (s i)) ∧ LocalMoment μ x (mass α s b) := by
  induction m generalizing n with
  | zero =>
    rw [Nat.add_zero] at h
    subst n
    exact ⟨r,c,(Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hc,by simp [Cell,sq]⟩,hr,hm⟩
  | succ m ih =>
    have hc' : ¬Function.Surjective c := by
      intro hsur
      have he := Fintype.card_le_of_surjective _ hsur
      rw [Fintype.card_fin,show Fintype.card (Cell p) = p^2 by simp [Cell,sq]] at he
      omega
    unfold Function.Surjective at hc'
    push_neg at hc'
    obtain ⟨a,ha₀⟩ := hc'
    have ha₁ : a ∉ range c := by rintro ⟨i,hi⟩;exact ha₀ i hi
    let j := fun i => F (0,i)
    have hj : Function.Injective j := fun _ _ he => (Prod.mk.inj (F.injective he)).2
    have hdj (b i) : j b ∉ range (r i) := hf _ _
    let r' : Bundle J (n+1) p := fun i => Fin.cons (j i) (r i)
    have hr' (i) : Function.Injective (r' i) :=
      Fin.cons_injective_of_injective (hdj i i) (hr i)
    let G : Fin m × Fin p ↪ J := ⟨fun b => F (b.1.succ,b.2),by
      intro b d he
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj (F.injective he)
      exact Prod.ext (Fin.succ_injective _ h₁) h₂⟩
    have hg (b i) : G b ∉ range (r' i) := by
      refine fresh_cons ?_ (hf _ _)
      intro he
      exact Fin.succ_ne_zero b.1 (Prod.mk.inj (F.injective he)).1
    have hz' (i) : ∀ᶠ w in 𝓝 x, Separated δ (keyed (r' i) w) := by
      filter_upwards [hz i] with w hw
      have he : keyed (r' i) w = Fin.cons (features w (j i)) (keyed (r i) w) := by
        funext k
        cases k using Fin.cases <;> simp [r',keyed]
      rw [he]
      exact separated_cons hw _
    exact ih (n:=n+1) (by omega) (Fin.cons_injective_of_injective ha₁ hc)
      hr' G hg hz' (extend_mass μ ha ha' hd hj hdj ha₁ hz hm)

theorem core_mass (ha : 0 < α) {r : Fin n → J} {c : Cols n p}
    (hm : minor (keyed r x) c ≠ 0) :
    LocalMoment μ x (mass α (fun _ => r) c) := by
  let t := |minor (keyed r x) c|/2
  have ht : 0 < t := half_pos (abs_pos.mpr hm)
  have he : ∀ᶠ w in 𝓝 x, t < |minor (keyed r w) c| :=
    ((minor_cont c).comp (keyed_cont r)).abs.continuousAt.eventually
      (lt_mem_nhds (half_lt_self (abs_pos.mpr hm)))
  apply localMoment_of_bound μ (ENNReal.pow_ne_top (n:=p) (invpow_ne_top α ht.ne'))
  filter_upwards [he] with w hw
  simp only [mass,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact pow_le_pow_left₀ bot_le (invpow_mono ha.le (by rw [abs_of_pos ht];exact hw.le)) _

theorem full_moment [NeZero p] (hH : p^3 ≤ Fintype.card J) (hx : output x = target)
    (ha : 0 < α) (ha' : α < 1) :
    ∃ (s : Bundle J (p^2) p) (b : Cols (p^2) p), Function.Bijective b ∧
      (∀ i, Function.Injective (s i)) ∧ LocalMoment μ x (mass α s b) := by
  classical
  obtain ⟨n,r,c,hn,hr,hc,hm,hcov⟩ := covered_minor (exact_covered hx)
  obtain ⟨δ,hd,hs⟩ := uniform_core hcov
  have hz : ∀ᶠ w in 𝓝 x, Separated δ (keyed r w) :=
    (keyed_cont r).continuousAt.eventually hs
  have hcard : Fintype.card (Fin (p^2-n) × Fin p) ≤ Fintype.card (↥(range r)ᶜ) := by
    rw [Fintype.card_compl_set,Set.card_range_of_injective hr,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    apply Nat.le_sub_of_add_le
    have h₁ := Nat.mul_le_mul_left n (show 1 ≤ p from NeZero.pos p)
    have h₂ := congrArg (fun k => k*p) (Nat.sub_add_cancel hn)
    rw [add_mul] at h₂
    nlinarith
  obtain ⟨G⟩ := Function.Embedding.nonempty_of_card_le hcard
  let F : Fin (p^2-n) × Fin p ↪ J := ⟨fun a => (G a).val,fun _ _ he =>
    G.injective (Subtype.ext he)⟩
  exact fill_blocks μ (r:=fun _ => r) ha ha' hd (Nat.add_sub_of_le hn) hc
    (fun _ => hr) F (fun a _ => (G a).property) (fun _ => hz) (core_mass μ ha hm)

#print axioms full_moment
end
end MAIS.O6
