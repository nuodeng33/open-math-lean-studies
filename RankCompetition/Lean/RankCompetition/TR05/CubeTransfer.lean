module

public import RankCompetition.TR05.CubePull
public import RankCompetition.TR05.CubeResolve

/-!
A witness at the largest required rank also separates every smaller
list of summands. Unused ordinary slots have zero weight.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Binary

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Growth
variable {d k j : ℕ}

open Block
variable {I : Type} {H : Labels I}

theorem rows {u : Position d} {x : Fin k → Position d} (e : ↥H.s ↪ Fin k)
    (hx : Function.Injective (fused u x))
    {y z : I → Position d} {t : I → ℝ} (ha : y H.a = u) (hb : y H.b = 0)
    (hy : ∀ i : H.s, y i = x (e i)) (h : Radix.Data (cube d) H y z t) :
    (z H.a = 0 ∧ z H.b = 0 ∧ t H.b = 0) ∧ ∀ i ∈ H.s, t i = 0 ∧ z i = 0 := by
  let c : Jet d := ((t H.b,z H.a),z H.b)
  let w (i : H.s) : Coeff d := (t i,z i)
  let b := Function.extend e w 0
  have he : assemble (tang (cube d)) x b = ∑ i ∈ H.s, (cube d).coeff y z t i := by
    rw [assemble_apply,sum_subtype H.s (fun _ => Iff.rfl)]
    symm
    refine sum_of_injOn e e.injective.injOn (fun i _ => mem_univ _) ?_ ?_
    · intro j _ hj
      have h' : ¬∃ i, e i = j := fun ⟨i,hi⟩ => hj ⟨i,mem_univ _,hi⟩
      simp [b,Function.extend_apply' _ _ _ h']
    intro i _
    rw [← hy i]
    simp [b,e.injective.extend_apply,w,Chart.coeff,tang]
  have hj : jet u c = (cube d).head H y z t := by
    rw [Chart.head,ha,hb];rfl
  have h₀ : fused u x (c,b) = 0 := by
    rw [fused,LinearMap.coprod_apply,he,hj]
    ext q
    simpa only [Pi.add_apply,Finset.sum_apply,Pi.zero_apply] using h q
  have h₁ : (c,b) = 0 := hx (h₀.trans (map_zero _).symm)
  refine ⟨⟨congrArg (fun v => v.1.1.2) h₁,congrArg (fun v => v.1.2) h₁,
    congrArg (fun v => v.1.1.1) h₁⟩,?_⟩
  intro i hi
  have hc : w ⟨i,hi⟩ = 0 := by
    simpa only [b,e.injective.extend_apply,Prod.snd_zero,Pi.zero_apply] using
      congrFun (congrArg Prod.snd h₁) (e ⟨i,hi⟩)
  exact ⟨congrArg Prod.fst hc,congrArg Prod.snd hc⟩

theorem enlarge [DecidableEq I] {n : Fin d → ℕ} (p : Full n)
    (hd : 0 < d) (hn : ∀ i, 2 ≤ n i)
    (h : Solves d k) (H : Labels I) (hs : H.s.card ≤ k) :
    ∃ y : I → Coord p univ → ℝ, ∀ z t, Radix.Data (chart p univ) H y z t →
      (z H.a = 0 ∧ z H.b = 0 ∧ t H.b = 0) ∧ ∀ i ∈ H.s, t i = 0 ∧ z i = 0 := by
  obtain ⟨u,x,hx⟩ := h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥H.s ≤ Fintype.card (Fin k) by simpa)
  obtain ⟨τ,hτ⟩ := representatives p hd hn
  let y (i : I) : Coord p univ → ℝ :=
    if h : i ∈ H.s then x (e ⟨i,h⟩) ∘ τ else if i = H.a then u ∘ τ else 0
  refine ⟨y,?_⟩
  intro z t ht
  have at_coord (j : Coord p univ) :
      (z H.a j = 0 ∧ z H.b j = 0 ∧ t H.b = 0) ∧ ∀ i ∈ H.s, t i = 0 ∧ z i j = 0 := by
    obtain ⟨f,hf,hj,hm⟩ := hτ j
    have he := restrict f hm ht
    have ha : y H.a ∘ f = u := by ext l; simp [y,H.ha,hf]
    have hb : y H.b ∘ f = 0 := by ext l; simp [y,H.hb,H.ne.symm]
    have hy (i : H.s) : y i ∘ f = x (e i) := by ext l; simp [y,i.property,hf]
    obtain ⟨⟨h₁,h₂,h₃⟩,h₄⟩ := rows e hx ha hb hy he
    refine ⟨⟨?_,?_,h₃⟩,fun i hi => ⟨(h₄ i hi).1,?_⟩⟩
    · simpa [hj] using congrFun h₁ (τ j)
    · simpa [hj] using congrFun h₂ (τ j)
    simpa [hj] using congrFun (h₄ i hi).2 (τ j)
  obtain ⟨j⟩ := has_coord p univ hn ⟨⟨0,hd⟩,mem_univ _⟩
  exact ⟨⟨funext fun i => (at_coord i).1.1, funext fun i => (at_coord i).1.2.1,
    (at_coord j).1.2.2⟩,fun i hi => ⟨((at_coord j).2 i hi).1,
      funext fun c => ((at_coord c).2 i hi).2⟩⟩

end RankCompetition.TR05.Binary
