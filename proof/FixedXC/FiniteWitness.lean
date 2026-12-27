module

public import FixedXC.MenuSample

/-! Sharp sample size and exact library thresholds in the dictionary metric. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

open PolygonXC.Dictionary StructureCompetition Set

namespace Library

variable {n m w j : ℕ} {K : Set (Fin n → ℝ)}

theorem finite_groups {T : Finset (Fin n → ℝ)} (hn : T.Nonempty)
    (hb : ∀ x ∈ T, Conic.Box x) (hj : 1 ≤ j) (hs : T.card ≤ j*w) :
    error (T : Set (Fin n → ℝ)) w j = 0 := by
  classical
  let _ : Nonempty ↥T := hn.to_subtype
  let e : ↥T ↪ Fin j × Fin w :=
    T.equivFin.toEmbedding.trans ((Fin.castLEEmb hs).trans finProdFinEquiv.symm.toEmbedding)
  let x (p : Fin j × Fin w) := Function.invFun e p
  let D (i : Fin j) : Dict n w := fun l k => ⟨(x (i,k)).val l,hb _ (x _).property l⟩
  have hc := T.finite_toSet.isCompact
  have ht : (T : Set (Fin n → ℝ)).Nonempty := hn
  refine le_antisymm (error_le_of_covers hc ht hj (D := D) ?_) (nonnegative hc ht _ hj)
  intro y hy
  let z := e ⟨y,hy⟩
  let a : Coef w := fun k => if k = z.2 then ⟨1,by constructor <;> norm_num⟩
    else ⟨0,by constructor <;> norm_num⟩
  refine ⟨z.1,a,dist_le_zero.mpr ?_⟩
  ext l
  unfold readout
  rw [Finset.sum_eq_single z.2]
  · have he : x z = ⟨y,hy⟩ := Function.leftInverse_invFun e.injective _
    simp only [a,D,ite_true,mul_one,Prod.mk.eta,he]
  · intro k _ hk
    simp [a,hk]
  · simp

/-- A single sample of any prescribed size realizes all finite-budget
thresholds simultaneously, in the actual metric of the dictionary model. -/
theorem prescribed_sample (hv : Convex ℝ K) (hn : K.Nonempty)
    (hb : ∀ x ∈ K, Conic.Box x) (hw : 1 ≤ w) (hr : w < Set.finrank ℝ K)
    (hm : 1 ≤ m) :
    ∃ T : Finset (Fin n → ℝ), T.card = m ∧ (T : Set (Fin n → ℝ)) ⊆ K ∧
      ∀ j : ℕ, 1 ≤ j → (error (T : Set (Fin n → ℝ)) w j = 0 ↔ m ≤ j*w) := by
  obtain ⟨T,ht,hK,hT⟩ := sample hv hn hw hr m
  have hne := Finset.card_pos.mp (ht.symm ▸ hm : 0 < T.card)
  refine ⟨T,ht,hK,fun j hj => ⟨fun he => ht ▸ hT.capacity hj he,fun h => ?_⟩⟩
  exact finite_groups hne (fun x hx => hb x (hK hx)) hj (ht.trans_le h)

/-- Precisely j*w+1 points are needed to witness strict positivity. -/
theorem smallest_witness (hv : Convex ℝ K) (hn : K.Nonempty)
    (hb : ∀ x ∈ K, Conic.Box x) (hw : 1 ≤ w) (hr : w < Set.finrank ℝ K)
    (hj : 1 ≤ j) :
    IsLeast {m : ℕ | ∃ T : Finset (Fin n → ℝ), T.card = m ∧ T.Nonempty ∧
      (T : Set (Fin n → ℝ)) ⊆ K ∧ 0 < error (T : Set (Fin n → ℝ)) w j} (j*w+1) := by
  constructor
  · obtain ⟨T,ht,hK,he⟩ := prescribed_sample hv hn hb hw hr (Nat.succ_pos (j*w))
    have hne := Finset.card_pos.mp (show 0 < T.card by omega)
    refine ⟨T,ht,hne,hK,lt_of_le_of_ne (nonnegative T.finite_toSet.isCompact hne _ hj) ?_⟩
    exact fun h => (Nat.not_succ_le_self (j*w)) ((he j hj).mp h.symm)
  · rintro m ⟨T,rfl,ht,hK,hp⟩
    exact Nat.lt_of_not_ge (fun h => hp.ne' (finite_groups ht (fun x hx => hb x (hK hx)) hj h))

end Library

end FixedXC
