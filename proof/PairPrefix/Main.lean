module

public import PairPrefix.Pivots
public import PairPrefix.Sequences

/-! PAIR-CHARTS. All ordered B and C pairs have the ordinary centered prefix presentation. -/
@[expose] public section
namespace MultiplicationBudget.PairPrefix
open Filter Topology Set ABCCommon Polynomial
noncomputable section

variable {p : Base} {P G D F H₀ L₀ f g h v : ℝ[X]} {A W Y : Space ℝ}
  {m n k : ℕ} {b c d e : ℝ}

theorem normalizedB (h : Pair G D) (mg : Head 20 G) (md : Head 12 D) :
    ∃ p : Base, D-T p ∈ U p ∧ ∃ f ∈ V p, ∃ g ∈ U p,
      Head 12 f ∧ Head 8 g ∧ G-f*g ∈ V p := by
  obtain ⟨b,H₀,A,W,Y,run,_,next,last,hg,hd,_⟩ := h.twenty mg.degree md.degree
  have he : b = 0 := by
    have eq := tilt12 run next hd md.monic md.degree
    rw [md.prev (by decide)] at eq
    linarith
  subst b
  obtain ⟨p,ha,hw⟩ := via_eq run next
  obtain ⟨f,hf,g,hg',mf,mm,df,dg,low⟩ :=
    last.represent (next.cap run.cap (by decide)) (by decide) hg mg.monic mg.degree
  have hc := next.cut run.cap (by decide) hg' (by omega)
  have hh := head_of_tilt mf df (by decide) (by rw [tilt12 run next hf mf df,mul_zero])
  have hi := head_of_tilt mm dg (by decide) (by rw [tilt8 run hc mm dg,mul_zero])
  subst A W
  have mt : (T p).Monic := (T_head p).monic
  exact ⟨p,high_rep run.cap hd (by rw [md.degree];decide) md.monic mt,f,hf,g,hc,hh,hi,low⟩

theorem normalizedC (h : Pair12 P D) (mp : Head 24 P) (md : Head 8 D) :
    ∃ p : Base, D-H p ∈ E ∧ ∃ f ∈ V p, ∃ g ∈ V p,
      Head 12 f ∧ Head 12 g ∧ P-f*g ∈ V p := by
  obtain ⟨b,H₀,A,W,Y,run,_,next,last,hp,_,hd⟩ := h.twentyFour md.degree
  have he : b = 0 := by
    have eq := tilt8 run (hd rfl) md.monic md.degree
    rw [md.prev (by decide)] at eq
    linarith
  subst b
  obtain ⟨p,ha,hw⟩ := via_eq run next
  obtain ⟨f,hf,g,hg,mf,mg,df,dg,low⟩ :=
    last.represent (next.cap run.cap (by decide)) (by decide) hp mp.monic mp.degree
  have hh := head_of_tilt mf df (by decide) (by rw [tilt12 run next hf mf df,mul_zero])
  have hi := head_of_tilt mg dg (by decide) (by rw [tilt12 run next hg mg dg,mul_zero])
  subst A W
  exact ⟨p,high_rep grow_E.cap (hd rfl) (by rw [md.degree];decide) md.monic (H_monic p),
    f,hf,g,hg,hh,hi,low⟩

end
end MultiplicationBudget.PairPrefix
