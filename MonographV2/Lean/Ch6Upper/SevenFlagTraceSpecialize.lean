import Ch6Upper.SevenFlagTraceFamily

/-! A fixed discrete history survives coefficientwise specialization.
Non-vanishing is used only for a coefficient nonzero at every index. -/
namespace MF25.SevenFlag
open Polynomial MultiplicationBudget
open BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

variable {ι K : Type} [Field K] {φ : (ι → ℝ) →+* K}

theorem pointwise_unit (φ : (ι → ℝ) →+* K) {a : ι → ℝ} (ha : ∀ i, a i ≠ 0) :
    φ a ≠ 0 := by
  have h : a * (fun i => (a i)⁻¹) = 1 := by
    funext i
    exact mul_inv_cancel₀ (ha i)
  have he := congrArg φ h
  intro hz
  rw [map_mul, map_one, hz, zero_mul] at he
  exact zero_ne_one he

theorem tracked_sub {p q : ι → ℝ[X]} {P Q : K[X]} (hp : Tracks φ p P)
    (hq : Tracks φ q Q) : Tracks φ (fun i => p i - q i) (P - Q) := by
  intro n
  simp only [coeff_sub, hp n, hq n]
  exact (map_sub φ (fun i => (p i).coeff n) (fun i => (q i).coeff n)).symm

theorem tracked_degree {p : ι → ℝ[X]} {P : K[X]} (h : Tracks φ p P)
    {n : ℕ} (hd : ∀ i, (p i).natDegree = n) : P.natDegree = n := by
  apply le_antisymm (h.degree (fun i => (hd i).le))
  by_cases hn : n = 0
  · rw [hn]; exact Nat.zero_le _
  apply le_natDegree_of_ne_zero
  rw [h n]
  apply pointwise_unit
  intro i
  rw [← hd i, coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (fun he => hn ((hd i).symm.trans (by rw [he, natDegree_zero])))

theorem tracked_clean {V : ι → Space ℝ} {W : Space K}
    {p : ι → ℝ[X]} {P : K[X]} (ht : Tracks φ p P)
    (hm : P ∈ W) (hf : ∀ i, Clean (V i) (p i))
    {n : ℕ} (hd : ∀ i, (p i).natDegree = n) (hn : 0 < n) :
    Clean W P := by
  have hp := tracked_degree ht hd
  refine ⟨hm, hp.symm ▸ hn, ?_, ?_⟩
  · change P.leadingCoeff = 1
    rw [← coeff_natDegree, hp, ht n]
    have hc : (fun i => (p i).coeff n) = 1 := by
      funext i
      rw [← hd i, coeff_natDegree]
      exact (hf i).normal
    rw [hc, map_one]
  · rw [ht 0, show (fun i => (p i).coeff 0) = 0 from funext fun i => (hf i).zero,
      map_zero]

theorem normalized_step_of_fresh {W : Space K} {s : State} (tr : ActualTrail W s)
    {F G H : K[X]} (hf : Clean W F) (hg : Clean W G)
    (hord : G.natDegree ≤ F.natDegree) (hh : H ∈ W)
    (fresh : (F*G-H).natDegree ∉ s.old) :
    ActualTrail (adjoin W (F*G))
      (addEdge s F.natDegree G.natDegree (F*G-H).natDegree) := by
  have hn : F*G-H ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at fresh
    exact fresh tr.fixed.1
  have out : F*G ∉ W := fun h => fresh (tr.pivots.mem (W.sub_mem h hh) hn)
  obtain ⟨v,u,hv,hz,zle,mon,eu,ez,rows,adj,hp⟩ :=
    monic_remainder_ch6 tr.pivots out tr.fixed.1
  have hin : F*G-H ∈ adjoin W (F*G) :=
    (adjoin W (F*G)).sub_mem (new_mem W (F*G)) (old_mem hh)
  have e := (Finset.mem_insert.mp (hp.mem hin hn)).resolve_right fresh
  rw [e]
  exact tr.step (show NormalizedStep W s.old F G v u from
    ⟨hf,hg,hord,out,hv,hz,zle,mon,eu,ez,rows,adj,hp⟩)

/-- A single family of gates with a prescribed discrete signature.
Only membership and coefficient equalities cross the homomorphism. -/
theorem specialize_gate (φ : (ι → ℝ) →+* K) (i₀ : ι)
    {V : ι → Space ℝ} {W : Space K} {s : State}
    (hreal : Realizes φ V W) (tr : ActualTrail W s)
    (f g v u : ι → ℝ[X])
    (h : ∀ i, NormalizedStep (V i) s.old (f i) (g i) (v i) (u i))
    {a b z : ℕ} (ha : ∀ i, (f i).natDegree = a) (hb : ∀ i, (g i).natDegree = b)
    (hz : ∀ i, (f i * g i - v i).natDegree = z) :
    ∃ W', Realizes φ (fun i => adjoin (V i) (f i * g i)) W' ∧
      ActualTrail W' (addEdge s a b z) := by
  obtain ⟨F, hF, tF⟩ := hreal f fun i => (h i).left.mem
  obtain ⟨G, hG, tG⟩ := hreal g fun i => (h i).right.mem
  obtain ⟨H, hH, tH⟩ := hreal v fun i => (h i).correction
  have dF := tracked_degree tF ha
  have dG := tracked_degree tG hb
  have dH := tracked_degree (tracked_sub (tF.mul tG) tH) hz
  have cleanF := tracked_clean (V := V) tF hF (fun i => (h i).left) ha
    ((ha i₀) ▸ (h i₀).left.positive)
  have cleanG := tracked_clean (V := V) tG hG (fun i => (h i).right) hb
    ((hb i₀) ▸ (h i₀).right.positive)
  have ord : G.natDegree ≤ F.natDegree := by
    rw [dG, dF, ← hb i₀, ← ha i₀]
    exact (h i₀).ord
  have fresh : (F*G-H).natDegree ∉ s.old := by
    rw [dH, ← hz i₀]
    exact (h i₀).fresh
  refine ⟨_, hreal.adjoin (tF.mul tG), ?_⟩
  have step := normalized_step_of_fresh tr cleanF cleanG ord hH fresh
  rwa [dF, dG, dH] at step

theorem Follows.specialize (φ : (ι → ℝ) →+* K) (i₀ : ι)
    {V : ι → Space ℝ} {es : List Edge} (h : ∀ i, Follows es (V i)) :
    ∃ W, Realizes φ V W ∧ ActualTrail W (replayEdges es) := by
  induction es generalizing V with
  | nil =>
    have hv : V = fun _ => inputs ℝ := funext fun i => (show V i = inputs ℝ from h i)
    rw [hv]
    exact ⟨_, realizes_inputs φ, ActualTrail.start⟩
  | cons e es ih =>
    rcases e with ⟨a,b,z⟩
    simp only [Follows] at h
    choose U f g v u hU step ha hb hz eq using h
    obtain ⟨W, hw, tr⟩ := ih hU
    rw [funext eq]
    exact specialize_gate φ i₀ hw tr f g v u step ha hb hz

#print axioms Follows.specialize
end
end MF25.SevenFlag
