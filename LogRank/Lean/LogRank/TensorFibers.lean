module

public import LogRank.ProductRate

/-!
Even for a non-Cartesian set of rows, the rank of a tensor
product has a lower bound from independent rows in the fibers.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Dilute

open Module ProductGrowth Matrix Finset
variable {X Y T Z I J : Type} [Fintype X] [Fintype Y] [Fintype T] [Fintype Z]
    [Fintype I] [Fintype J] {n k : ℕ}

def table (f : X → Y → Bool) (g : T → Z → Bool) : X × T → Y × Z → Bool :=
  fun a b => f a.1 b.1 && g a.2 b.2

omit [Fintype X] [Fintype T] [Fintype Y] [Fintype Z] in
theorem entry (f : X → Y → Bool) (g : T → Z → Bool) (x : X × T) (y : Y × Z) :
    bitMatrix (table f g) x y = bitMatrix f x.1 y.1 * bitMatrix g x.2 y.2 := by
  cases hf : f x.1 y.1 <;> cases hg : g x.2 y.2 <;> simp [bitMatrix_apply,table,hf,hg]

omit [Fintype Y] [Fintype Z] in
theorem tensor_independent {u : I → Y → ℝ} {v : I → J → Z → ℝ}
    (hu : LinearIndependent ℝ u) (hv : ∀ i, LinearIndependent ℝ (v i)) :
    LinearIndependent ℝ (fun ij : I × J => fun yz : Y × Z =>
      u ij.1 yz.1 * v ij.1 ij.2 yz.2) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h ij
  have he (z : Z) : ∑ i, (∑ j, c (i,j) * v i j z) • u i = 0 := by
    funext y
    have hm := congrFun h (y,z)
    simp only [Fintype.sum_prod_type,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
      at hm
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Finset.sum_mul]
    exact (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring).trans hm
  apply Fintype.linearIndependent_iff.mp (hv ij.1) (fun j => c (ij.1,j)) _ ij.2
  funext z
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  exact Fintype.linearIndependent_iff.mp hu _ (he z) _

omit [Fintype X] in
theorem basis_rows (f : X → Y → Bool) (A : Finset X)
    (h : n ≤ (bitMatrix (strip f A)).rank) :
    ∃ a : Fin n → X, (∀ i, a i ∈ A) ∧ LinearIndependent ℝ (fun i => (bitMatrix f).row (a i)) := by
  obtain ⟨c,hc,_⟩ := code_columns (bitMatrix (strip f A))ᵀ
  rw [← rank_transpose] at h
  let e := Fin.castLEEmb h
  exact ⟨fun i => (c (e i)).val,fun i => (c (e i)).property,hc.comp e e.injective⟩

omit [Fintype X] [Fintype T] in
theorem fiber_lower (f : X → Y → Bool) (g : T → Z → Bool) (F : Finset (X × T))
    (A : Finset X) (ha : n ≤ (bitMatrix (strip f A)).rank)
    (hb : ∀ x ∈ A, ∃ B : Finset T, k ≤ (bitMatrix (strip g B)).rank ∧
      ∀ t ∈ B, (x,t) ∈ F) :
    n*k ≤ (bitMatrix (strip (table f g) F)).rank := by
  obtain ⟨a,hx,hi⟩ := basis_rows f A ha
  have H (i) : ∃ b : Fin k → T, (∀ j, (a i,b j) ∈ F) ∧
      LinearIndependent ℝ (fun j => (bitMatrix g).row (b j)) := by
    obtain ⟨B,hd,hm⟩ := hb _ (hx i)
    obtain ⟨b,he,hj⟩ := basis_rows g B hd
    exact ⟨b,fun j => hm _ (he j),hj⟩
  choose b hmem hj using H
  let w := fun ij : Fin n × Fin k => (bitMatrix (table f g)).row (a ij.1,b ij.1 ij.2)
  have hw : LinearIndependent ℝ w := by
    have he : w = fun ij yz =>
        (bitMatrix f).row (a ij.1) yz.1 * (bitMatrix g).row (b ij.1 ij.2) yz.2 := by
      funext ij yz
      exact entry f g (a ij.1,b ij.1 ij.2) yz
    rw [he]
    exact tensor_independent (u := fun i : Fin n => (bitMatrix f).row (a i))
      (v := fun (i : Fin n) (j : Fin k) => (bitMatrix g).row (b i j)) hi hj
  have hle : Paired.family w ≤ RealMenu.rowSpace (table f g) F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨ij,rfl⟩
    exact RealMenu.row_mem (table f g) (hmem ij.1 ij.2)
  have hr := ProductGrowth.mono hle
  unfold dim Paired.family at hr
  rwa [finrank_span_eq_card hw,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    RealMenu.rowSpace_dim] at hr

end LogRank.Dilute
