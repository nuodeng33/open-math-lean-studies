module
public import Minimax
@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Finset Set Metric
noncomputable section
def directedVertexDist {s : ℕ} (T:Finset (Word s)) : ℝ :=
  (univ:Finset (Word s)).sup' univ_nonempty fun σ=>infDist (vertex σ) (menuHull T)

theorem mix_coord_dist {s : ℕ} (T : Finset (Word s)) {x : Fin s → ℝ} (σ : Word s)
    (l : Word s → ℝ) (ln : ∀τ∈T,0≤l τ) (lm : (∑τ∈T,l τ)=1)
    (v : ∀i, ∑τ∈T,l τ*signBit (τ i)=x i) (i : Fin s) :
    dist (vertex σ i) (x i) = 2*bitError T l σ i := by
  have h := bit_error_complement T l σ i
  have e : 0≤ bitError T l σ i := by
    apply sum_nonneg;intro τ ht
    split
    · exact le_rfl
    · exact ln _ ht
  rw [lm,v i] at h
  rw [Real.dist_eq]
  change |signBit (σ i)-x i| = _
  cases b : σ i <;> rw [b] at h <;> norm_num [signBit] at h ⊢
  · rw [abs_of_nonpos (by linarith)];linarith
  · rw [abs_of_nonneg (by linarith)];linarith

theorem directed_vertex_distance (s : ℕ) (hs : 0<s) (T : Finset (Word s)) (ht:T.Nonempty) :
    sSup (cubeValues T ht) = directedVertexDist T/2 := by
  classical
  let E := sSup (cubeValues T ht)
  have cpt : IsCompact (menuHull T) := (T.finite_toSet.image vertex).isCompact_convexHull ℝ
  have ne : (menuHull T).Nonempty := by
    obtain ⟨t,ht⟩:=ht;exact ⟨vertex t,subset_convexHull ℝ _ ⟨t,ht,rfl⟩⟩
  apply le_antisymm
  · apply loss_of_encoder hs
    intro σ
    obtain ⟨x,hx,hd⟩:=cpt.exists_infDist_eq_dist ne (vertex σ)
    obtain ⟨l,ln,lm,v⟩:=word_hull_mixture T hx
    refine ⟨l,ln,lm,fun i=>?_⟩
    have a := (dist_pi_le_iff dist_nonneg).mp (le_refl (dist (vertex σ) x)) i
    rw [mix_coord_dist T σ l ln lm v i,←hd] at a
    have b := Finset.le_sup' (f:=fun τ : Word s=>infDist (vertex τ) (menuHull T)) (mem_univ σ)
    change _≤directedVertexDist T at b
    linarith
  · apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    apply Finset.sup'_le
    intro σ _
    obtain ⟨l,ln,lm,er⟩ := (encoder_all_thresholds hs T ht E).mp le_rfl σ
    let x : Fin s → ℝ := ∑τ∈T,l τ • vertex τ
    have hx : x∈menuHull T := (convex_convexHull ℝ _).sum_mem ln lm fun τ hτ=>subset_convexHull ℝ _ ⟨τ,hτ,rfl⟩
    have he (i : Fin s) : ∑τ∈T,l τ*signBit (τ i)=x i := by simp [x,vertex,Finset.sum_apply]
    refine (infDist_le_dist_of_mem hx).trans ?_
    have hpos : 0≤E := by
      let i : Fin s:=⟨0,hs⟩
      have eb : 0≤bitError T l σ i := by
        apply sum_nonneg;intro τ hτ;split
        · exact le_rfl
        · exact ln _ hτ
      exact eb.trans (er i)
    apply (dist_pi_le_iff (by change 0≤E*2;positivity)).mpr
    intro i
    rw [mix_coord_dist T σ l ln lm he i]
    change _≤E*2
    linarith [er i]
#print axioms directed_vertex_distance
end
end StructureCompetition.Angular.WeightedCube
