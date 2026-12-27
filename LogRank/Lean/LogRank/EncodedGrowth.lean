module

public import LogRank.SpaceCalculus

/-! Operations on polynomial encodings, with a joint degree bound.
The parameter functions themselves need not belong to the space. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relations
open ProductGrowth MvPolynomial

variable {X T ι κ : Type} {d e H J : ℕ} {P U : Space X}

/-- The space of degree-bounded polynomial outputs on a finite list. -/
def view (z : X → ι → ℝ) (d : ℕ) : Space X where
  carrier := {w | ∃ A : MvPolynomial ι ℝ, A.totalDegree ≤ d ∧ ∀ x, eval (z x) A = w x}
  zero_mem' := ⟨0,by simp,by simp⟩
  add_mem' := by
    rintro a b ⟨A,hA,ha⟩ ⟨B,hB,hb⟩
    exact ⟨A+B,(totalDegree_add _ _).trans (max_le hA hB),
      fun x => by rw [map_add,ha,hb,Pi.add_apply]⟩
  smul_mem' := by
    rintro c a ⟨A,hA,ha⟩
    refine ⟨C c * A,(totalDegree_mul _ _).trans ?_,fun x => ?_⟩
    · rwa [totalDegree_C,zero_add]
    rw [map_mul,MvPolynomial.eval_C,ha,Pi.smul_apply,smul_eq_mul]

theorem view_one (z : X → ι → ℝ) (d : ℕ) : 1 ≤ view z d :=
  Submodule.one_le.mpr ⟨1,by simp,by simp⟩

theorem view_mono (z : X → ι → ℝ) (h : d ≤ e) : view z d ≤ view z e := by
  rintro w ⟨A,hd,he⟩
  exact ⟨A,hd.trans h,he⟩

theorem view_mul (z : X → ι → ℝ) (d e : ℕ) : view z d * view z e ≤ view z (d+e) := by
  apply Submodule.mul_le.mpr
  rintro a ⟨A,hA,ha⟩ b ⟨B,hB,hb⟩
  exact ⟨A*B,(totalDegree_mul _ _).trans (Nat.add_le_add hA hB),
    fun x => by rw [map_mul,ha,hb,Pi.mul_apply]⟩

theorem view_rename (z : X → ι → ℝ) (d : ℕ) (l : ι → κ)
    (t : X → κ → ℝ) (he : ∀ x i, t x (l i) = z x i) : view z d ≤ view t d := by
  rintro w ⟨A,hd,ha⟩
  refine ⟨rename l A,(totalDegree_rename_le _ _).trans hd,fun x => ?_⟩
  rw [eval_rename,show t x ∘ l = z x by exact funext (he x),ha]

theorem encoded_iff :
    Encoded P H ↔ ∃ p ≤ H, ∃ z : X → Fin p → ℝ, P ≤ view z (2^H) := by
  constructor
  · rintro ⟨p,hp,z,hz⟩
    exact ⟨p,hp,z,fun w hw => hz ⟨w,hw⟩⟩
  rintro ⟨p,hp,z,hz⟩
  exact ⟨p,hp,z,fun w => hz w.property⟩

theorem Encoded.sub (hp : Encoded P H) (h : U ≤ P) : Encoded U H := by
  obtain ⟨p,hp,z,hz⟩ := encoded_iff.mp hp
  exact encoded_iff.mpr ⟨p,hp,z,h.trans hz⟩

theorem Encoded.restrict (hp : Encoded P H) (l : T → X) : Encoded (pull l P) H := by
  obtain ⟨p,hp,z,hz⟩ := encoded_iff.mp hp
  refine encoded_iff.mpr ⟨p,hp,z ∘ l,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨A,hA,ha⟩ := hz hw
  exact ⟨A,hA,fun x => ha (l x)⟩

theorem view_power {z : X → ι → ℝ} (h : P ≤ view z d) (n : ℕ) :
    P^n ≤ view z (n*d) := by
  induction n with
  | zero => rw [pow_zero]; exact view_one _ _
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul]
    exact (prod_le ih h).trans (view_mul z _ _)

theorem Encoded.power (hp : Encoded P H) (n : ℕ) (hn : n ≤ 2^J) :
    Encoded (P^n) (H+J) := by
  obtain ⟨p,hp,z,hz⟩ := encoded_iff.mp hp
  refine encoded_iff.mpr ⟨p,by omega,z,(view_power hz n).trans (view_mono z ?_)⟩
  rw [Nat.add_comm H J,pow_add]
  exact Nat.mul_le_mul_right _ hn

/-- Independent encodings can be used as disjoint lists of variables. -/
theorem Encoded.layer (hP : Encoded P H) (hU : Encoded U J) :
    Encoded (P ⊔ U*P) (H+J+1) := by
  obtain ⟨p,hp,z,hz⟩ := encoded_iff.mp hP
  obtain ⟨q,hq,w,hw⟩ := encoded_iff.mp hU
  let a := Fintype.equivFin (Fin p ⊕ Fin q)
  let t := fun (x : X) i => Sum.elim (z x) (w x) (a.symm i)
  have hz' : P ≤ view t (2^H) := hz.trans
    (view_rename z _ (a ∘ Sum.inl) t fun x i => by simp [t])
  have hw' : U ≤ view t (2^J) := hw.trans
    (view_rename w _ (a ∘ Sum.inr) t fun x i => by simp [t])
  have hn : Fintype.card (Fin p ⊕ Fin q) ≤ H+J+1 := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    omega
  refine encoded_iff.mpr ⟨_,hn,t,sup_le
    (hz'.trans (view_mono t (Nat.pow_le_pow_right (by decide) (by omega)))) ?_⟩
  refine ((prod_le hw' hz').trans (view_mul t _ _)).trans (view_mono t ?_)
  rw [pow_succ',two_mul]
  exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) (by omega))
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem view_size [Fintype X] [Fintype ι] (z : X → ι → ℝ) (d : ℕ) :
    dim (view z d) ≤ (d+1)^Fintype.card ι := by
  let V := view z d
  let b := V.subtype ∘ Module.finBasis ℝ V
  let M := Matrix.of fun x i => b i x
  have hr : M.rank = dim V := by
    rw [← Matrix.finrank_span_range_col]
    change dim (Submodule.span ℝ (Set.range b)) = _
    rw [show Submodule.span ℝ (Set.range b) = V from basis_span V]
  have hv (i) : ∃ A : MvPolynomial ι ℝ, A.totalDegree ≤ d ∧ ∀ x, eval (z x) A = b i x :=
    ((Module.finBasis ℝ V) i).property
  choose A hd he using hv
  rw [show view z d = V from rfl,← hr]
  exact Scores.rank_evaluation M z (fun _ => 1) A
    (fun i j => (degreeOf_le_totalDegree _ _).trans (hd i))
    (fun x i => by rw [one_mul,he]; rfl)

theorem Encoded.size [Fintype X] (h : Encoded P H) :
    dim P ≤ 2^((H+1)*H) := by
  obtain ⟨p,hp,z,hz⟩ := encoded_iff.mp h
  refine ((ProductGrowth.mono hz).trans (view_size z _)).trans ?_
  rw [Fintype.card_fin,pow_mul]
  have hb : 2^H+1 ≤ 2^(H+1) := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)
  exact (Nat.pow_le_pow_left hb p).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) hp)

end LogRank.Relations
