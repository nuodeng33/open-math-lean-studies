module

public import RankCompetition.TR05.JetTerminalWeightPath
public import RankCompetition.TR05.JetTerminalScalar

/-!
Any independent finite frame can be realized by integer shifts of a single list
of coefficients. Apply the scalar triangular frame to obtain the full size range.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter
open scoped Topology Classical

namespace RankCompetition.TR05.Jet.Terminal.Weight

variable {N u k L : ℕ} (P : Layout N (u-1)) (g : ℕ → Fin k → ℝ) (b : Fin L → ℕ)

theorem independent_rescale (hb : ∀ i, b i < N) {t : ℝ} (ht : t ≠ 0)
    (hi : LinearIndependent ℝ (moving P g b t)) :
    LinearIndependent ℝ (observed (N:=N) (u:=u) P.gap (weighted (P.len none) g t) b) := by
  let f : (Fin k × Fin L → ℝ) →ₗ[ℝ] (Fin k × Fin L → ℝ) :=
    { toFun := fun v i => t ^ b i.2 * v i
      map_add' := by intros; funext i; simp only [Pi.add_apply, mul_add]
      map_smul' := by intros; funext i; simp only [Pi.smul_apply, RingHom.id_apply,
        smul_eq_mul]; ring }
  let c (z : Index N u) : ℝˣ := Units.mk0 (t ^ degree P z) (pow_ne_zero _ ht)
  have he : f ∘ observed (N:=N) (u:=u) P.gap (weighted (P.len none) g t) b =
      c • moving P g b t := by
    funext z i
    exact (rescale P g b hb t z i).symm
  exact LinearIndependent.of_comp f (he.symm ▸ hi.units_smul c)

theorem exists_reading (hb : ∀ i, b i < N)
    (hi : LinearIndependent ℝ (moving P g b 0)) :
    ∃ G : ℕ → Fin k → ℝ, LinearIndependent ℝ (observed (N:=N) (u:=u) P.gap G b) := by
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), LinearIndependent ℝ (moving P g b t) :=
    (continuous_moving P g b).continuousAt (isOpen_setOfPred_linearIndependent.mem_nhds hi)
  have hn : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t,ht,hi'⟩ := (hn.and (h.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨_, independent_rescale P g b hb ht hi'⟩

end RankCompetition.TR05.Jet.Terminal.Weight

namespace RankCompetition.TR05.Jet.Terminal

open Weight

theorem HasFrame.canRead {N u k L : ℕ} (h : HasFrame N u k L) : CanRead N u k L := by
  obtain ⟨len,W,e,b,hp,hs,hw,hb,hi⟩ := h
  let P : Layout N (u-1) := ⟨len,hp,hs⟩
  have h0 : LinearIndependent ℝ (moving P (P.pack W e) b 0) := by
    rw [moving_zero]
    exact leading_independent P W e b hw hb hi
  obtain ⟨G,hG⟩ := exists_reading P (P.pack W e) b hb h0
  exact ⟨P.gap,G,b,P.gap_injective,P.gap_bounds,hb,hG⟩

theorem canRead (N u k L : ℕ) (hu : 1 ≤ u) (hk : u < k) (hn : k+u ≤ N)
    (hm : N*u+1 ≤ k*L) : CanRead N u k L :=
  (hasFrame N u k L hu hk hn hm).canRead

end RankCompetition.TR05.Jet.Terminal
