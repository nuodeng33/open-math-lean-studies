import KSFullCorrect

namespace KSTower.Pair

variable {ι R : Type*} [Ring R] [Fintype ι] [DecidableEq ι]
variable (D : Pair R) {ℓ : ι → ℕ} {A : Matrix ι ι R}

theorem jet {C : Corners D ι} (hs : C.supported A) (hw : weight ℓ 1 A) (ha : (D.blocks ι).joint A) (n : ℕ) :
    ∃ T, C.supported T ∧ T ∈ (D.blocks ι).zero ∧ order ℓ 2 T ∧
      order ℓ (n+2) ((D.blocks ι).curvature (A + (D.blocks ι).δ T)) := by
  induction n with
  | zero =>
    refine ⟨0,map_zero C.cut,(D.blocks ι).zero.zero_mem,fun _ _ _ => rfl,?_⟩
    simp only [map_zero,add_zero,curvature,ha.2.1,zero_add]
    exact hw.ord.mul hw.ord
  | succ n ih =>
    obtain ⟨T,sT,hT,oT,hc⟩ := ih
    have hB := (D.blocks ι).one.add_mem ha.1 ((D.blocks ι).δ₀ hT)
    have hO : order ℓ 1 (A + (D.blocks ι).δ T) :=
      hw.ord.add ((oT.mapBy D.δ).mono (by decide))
    have sB := Corners.plus hs (Corners.take_delta sT (Or.inl hT))
    obtain ⟨U,sU,hU,oU,k⟩ := D.improve sB (by omega) hB hO hc
      ((D.blocks ι).curvaturePreimage _ _ ha hT)
    refine ⟨T-U,Corners.minus sT sU,(D.blocks ι).zero.sub_mem hT hU,oT.sub (oU.ord.mono (by omega)),?_⟩
    rw [map_sub,←add_sub_assoc]
    exact k

def integrates (ℓ : ι → ℕ) (A B : Matrix ι ι R) : Prop :=
  B ∈ (D.blocks ι).one ∧ order ℓ 1 B ∧
  ((D.blocks ι).d B + B*B = 0) ∧
  ∀ i j, ℓ i = ℓ j + 1 → ∃ t, t ∈ D.zero ∧ B i j = A i j + D.d t

/-- Finite Maurer–Cartan realization. Each higher correction is
delta-exact. The original primary arrows are preserved in cohomology. -/
theorem finiteMC {C : Corners D ι} (hs : C.supported A) (b : ℕ) (bound : ∀ i, ℓ i ≤ b) (hw : weight ℓ 1 A)
    (ha : (D.blocks ι).primary A) :
    ∃ H T, C.supported H ∧ C.supported T ∧ H ∈ (D.blocks ι).zero ∧ T ∈ (D.blocks ι).zero ∧ weight ℓ 1 H ∧
      order ℓ 2 T ∧ D.integrates ℓ A (A+(D.blocks ι).d H + (D.blocks ι).δ T) := by
  obtain ⟨H,sH,hH,oH,p⟩ := D.chooseJoint hs hw ha
  have w : weight ℓ 1 (A+(D.blocks ι).d H) := hw.add (oH.mapBy D.d)
  obtain ⟨T,sT,hT,oT,e⟩ := D.jet (Corners.plus hs (Corners.take_d sH (Or.inl hH))) w p (b-1)
  refine ⟨H,T,sH,sT,hH,hT,oH,oT,(D.blocks ι).one.add_mem p.1 ((D.blocks ι).δ₀ hT),
      w.ord.add ((oT.mapBy D.δ).mono (by decide)),e.lower b bound (by omega),?_⟩
  intro i j hij
  refine ⟨H i j,hH i j,?_⟩
  rw [Matrix.add_apply,Matrix.add_apply,block_d,block_δ,oT i j (by omega),map_zero,add_zero]

theorem retain {B : Matrix ι ι R} (h : D.integrates ℓ A B)
    (i j : ι) (hij : ℓ i = ℓ j + 1) (ha : ¬∃ t, D.d t = A i j) :
    ¬∃ t, D.d t = B i j := by
  obtain ⟨t,_,e⟩ := h.2.2.2 i j hij
  rintro ⟨s,hs⟩
  exact ha ⟨s-t,by rw [map_sub,hs,e,add_sub_cancel_right]⟩

end KSTower.Pair
