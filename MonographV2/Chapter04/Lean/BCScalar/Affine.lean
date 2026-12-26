module

public import BCScalar.Terminal

/-! PAIR-CHARTS. Changing the common input and overall output scale preserves the ordered register history. -/
@[expose] public section
namespace MultiplicationBudget.BCScalar
open Filter Topology Set ABCCommon Polynomial PairPrefix
noncomputable section

variable {A W Y Z : Space ℝ} {G D F f g w P : ℝ[X]} {p : Base} {s : Kind}
  {m n k : ℕ} {a b c t : ℝ}

def act (a t : ℝ) (P : ℝ[X]) := a • taylor t P

lemma moved_via (t : ℝ) (h : Via A m n W) : Via (move t A) m n (move t W) := by
  obtain ⟨f,hf,g,hg,mf,mg,df,dg,rfl⟩ := h
  have mt (p : ℝ[X]) (hp : p.Monic) : (taylor t p).Monic := by
    rw [Monic.def,leadingCoeff_taylor];exact hp
  exact ⟨_,move_row t hf,_,move_row t hg,mt f mf,mt g mg,
    (natDegree_taylor ..).trans df,(natDegree_taylor ..).trans dg,
    by rw [move_extend,taylor_mul]⟩

theorem Path.affine (h : Path s P) (ha : a ≠ 0) (t : ℝ) : Path s (act a t P) := by
  obtain ⟨hd,A,W,Y,Z,h,h₆,hP⟩ := h
  exact ⟨by rw [act,natDegree_smul _ ha,natDegree_taylor,hd],_,_,_,_,
    ⟨move_grow t h.run,moved_via t h.four,moved_via t h.five⟩,moved_via t h₆,
    (move t Z).smul_mem a (move_row t hP)⟩

theorem Path.normalize (h : Path s P) :
    ∃ F, Path s F ∧ Head 32 F ∧ ∃ a t : ℝ, a ≠ 0 ∧ P = act a t F := by
  have hd := h.1
  have hn : P.coeff 32 ≠ 0 := by
    rw [←hd,coeff_natDegree]
    apply leadingCoeff_ne_zero.mpr
    exact ne_zero_of_natDegree_gt (by omega : 0 < P.natDegree)
  have hm : Path s (normal 32 P) := by
    have hv := h.affine (inv_ne_zero hn) (drift 32 P)
    rwa [normal,unit,map_smul]
  refine ⟨normal 32 P,hm,normal_head (by decide) hd.le hn,P.coeff 32,-drift 32 P,hn,?_⟩
  rw [act,normal,taylor_taylor,neg_add_cancel,taylor_zero,unit,smul_inv_smul₀ hn]

theorem affine_iff (s : Kind) (P : ℝ[X]) :
    Path s P ↔ ∃ G D, Head s.m G ∧ Head s.n D ∧ s.relation G D ∧
      ∃ u a t, a ≠ 0 ∧ P = act a t (terminal s G D u) := by
  constructor
  · intro h
    obtain ⟨F,hf,hm,a,t,ha,rfl⟩ := h.normalize
    obtain ⟨G,D,mg,md,hg,u,rfl⟩ := (centered_iff _ _).mp ⟨hf,hm⟩
    exact ⟨G,D,mg,md,hg,u,a,t,ha,rfl⟩
  rintro ⟨G,D,mg,md,hg,u,a,t,ha,rfl⟩
  exact (true_terminal hg mg md u).1.affine ha t

end
end MultiplicationBudget.BCScalar
