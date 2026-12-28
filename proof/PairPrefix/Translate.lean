module

public import PairPrefix.Head

/-! PAIR-CHARTS. Moving the input variable preserves the whole computation, including ordered final degrees. -/
@[expose] public section
namespace MultiplicationBudget.PairPrefix
open Filter Topology Set ABCCommon Polynomial
noncomputable section

variable {p : Base} {P G D F H₀ L₀ f g h v : ℝ[X]} {A W Y : Space ℝ}
  {m n k : ℕ} {b c d e : ℝ}

def move (b : ℝ) (W : Space ℝ) := W.map (taylor b)

lemma move_row (b : ℝ) (hp : P ∈ W) : taylor b P ∈ move b W :=
  Submodule.mem_map.mpr ⟨P,hp,rfl⟩

lemma move_input (b : ℝ) : move b (inputs ℝ) = inputs ℝ := by
  apply le_antisymm
  · intro q hq
    obtain ⟨f,hf,rfl⟩ := Submodule.mem_map.mp hq
    apply linear_mem
    rw [natDegree_taylor]
    exact cap_input _ hf
  intro q hq
  refine Submodule.mem_map.mpr ⟨taylor (-b) q,linear_mem ?_,?_⟩
  · rw [natDegree_taylor]
    exact cap_input _ hq
  rw [taylor_taylor,add_neg_cancel,taylor_zero]

lemma move_extend (b : ℝ) (W : Space ℝ) (p : ℝ[X]) :
    move b (addRow W p) = addRow (move b W) (taylor b p) := by
  apply le_antisymm
  · intro r hr
    obtain ⟨s,hs,rfl⟩ := Submodule.mem_map.mp hr
    obtain ⟨w,hw,a,rfl⟩ := splitRow hs
    rw [map_add,map_smul]
    exact (addRow _ _).add_mem (oldRow (move_row b hw))
      ((addRow _ _).smul_mem a (newRow _ _))
  exact extendRow (move_row b (newRow W p)) (Submodule.map_mono le_sup_left)

lemma move_grow (b : ℝ) (h : Grow n W) : Grow n (move b W) := by
  induction h with
  | start => rw [move_input];exact Grow.start
  | step _ hf hg ih =>
    rw [move_extend,taylor_mul]
    exact ih.step (move_row b hf) (move_row b hg)

theorem move_B (b : ℝ) (h : Pair G D) : Pair (taylor b G) (taylor b D) := by
  obtain ⟨W,hw,hg,hd⟩ := h
  exact ⟨_,move_grow b hw,move_row b hg,move_row b hd⟩

theorem move_C (b : ℝ) (h : Pair12 P D) : Pair12 (taylor b P) (taylor b D) := by
  obtain ⟨W,hw,x,hx,y,hy,dx,dy,hp,hd⟩ := h
  have hp' := move_row b hp
  have hd' := move_row b hd
  rw [move_extend,taylor_mul] at hp' hd'
  exact ⟨_,move_grow b hw,_,move_row b hx,_,move_row b hy,
    (natDegree_taylor ..).trans dx,(natDegree_taylor ..).trans dy,hp',hd'⟩

lemma scale_B (c d : ℝ) (h : Pair G D) : Pair (c • G) (d • D) := by
  obtain ⟨W,hw,hg,hd⟩ := h
  exact ⟨W,hw,W.smul_mem c hg,W.smul_mem d hd⟩

lemma scale_C (c d : ℝ) (h : Pair12 P D) : Pair12 (c • P) (d • D) := by
  obtain ⟨W,hw,x,hx,y,hy,dx,dy,hp,hd⟩ := h
  exact ⟨W,hw,x,hx,y,hy,dx,dy,(addRow W (x*y)).smul_mem c hp,
    (addRow W (x*y)).smul_mem d hd⟩

end
end MultiplicationBudget.PairPrefix
