module

public import PairPrefix.Head

/-! PAIR-CHARTS. Every true pair has one common input centering before taking closure. -/
@[expose] public section
namespace MultiplicationBudget.PairPrefix
open Filter Topology Set ABCCommon Polynomial
noncomputable section

variable {p : Base} {P G D F H₀ L₀ f g h v : ℝ[X]} {A W Y : Space ℝ}
  {m n k : ℕ} {b c d e : ℝ}

lemma tilt20 (run : Tower A b H₀) (next : Via A 8 4 W) (last : Via W 12 8 Y)
    (hg : G ∈ Y) (hm : G.Monic) (hd : G.natDegree = 20) : G.nextCoeff = 5*b := by
  have wc : Cap W 12 := next.cap run.cap (by decide)
  obtain ⟨x,hx,y,hy,mx,my,dx,dy,rfl⟩ := last
  rw [high_prev wc hg (by omega) hm (mx.mul my),mx.nextCoeff_mul my,
    tilt12 run next hx mx dx,tilt8 run (next.cut run.cap (by decide) hy (by omega)) my dy]
  ring

lemma tilt24 (run : Tower A b H₀) (next : Via A 8 4 W) (last : Via W 12 12 Y)
    (hp : P ∈ Y) (hm : P.Monic) (hd : P.natDegree = 24) : P.nextCoeff = 6*b := by
  have wc : Cap W 12 := next.cap run.cap (by decide)
  obtain ⟨x,hx,y,hy,mx,my,dx,dy,rfl⟩ := last
  rw [high_prev wc hp (by omega) hm (mx.mul my),mx.nextCoeff_mul my,
    tilt12 run next hx mx dx,tilt12 run next hy my dy]
  ring

theorem sharedB (h : Pair G D) (mg : G.Monic) (md : D.Monic)
    (dg : G.natDegree = 20) (dd : D.natDegree = 12) :
    G.nextCoeff / 20 = D.nextCoeff / 12 := by
  obtain ⟨_,_,_,_,_,run,_,next,last,hg,hd,_⟩ := h.twenty dg dd
  rw [tilt20 run next last hg mg dg,tilt12 run next hd md dd]
  ring

theorem sharedC (h : Pair12 P D) (mp : P.Monic) (md : D.Monic)
    (dp : P.natDegree = 24) (dd : D.natDegree = 8) :
    P.nextCoeff / 24 = D.nextCoeff / 8 := by
  obtain ⟨_,_,_,_,_,run,_,next,last,hp,_,hd⟩ := h.twentyFour dd
  rw [tilt24 run next last hp mp dp,tilt8 run (hd rfl) md dd]
  ring

end
end MultiplicationBudget.PairPrefix
