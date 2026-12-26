module

public import RankCompetition.NR01.TransferScaleBilinear

/-! Off-diagonal orthogonality can be preserved along with
the support and all strict signs used in reconstruction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale

variable {n d : ℕ}

def Same (x y : ℝ) := 0 ≤ y ∧ (y = 0 ↔ x = 0)

namespace Pairing

variable (B : Pairing n d)

lemma eventual_sign {x : Profile d} {a : ℕ → Profile d}
    (ha : Approximates n (B.pinned x) x a)
    (hx : ∀ i, 0 ≤ B.form x (unitAt i)) :
    ∀ᶠ m in atTop, ∀ i, Same (B.form x (unitAt i)) (B.form (a m) (unitAt i)) := by
  rw [Filter.eventually_all]
  intro i
  rcases (hx i).eq_or_lt with he|hp
  · exact Eventually.of_forall fun m => by
      have h₀ := (ha.1 m).1 i he.symm
      exact ⟨h₀.ge,iff_of_true h₀ he.symm⟩
  have ht := B.limit ha.2 (tendsto_const_nhds (x := unitAt i))
  exact (ht.eventually (Ioi_mem_nhds hp)).mono fun _ h =>
    ⟨le_of_lt h,iff_of_false (ne_of_gt h) hp.ne'⟩

lemma maintain (hn : 0 < n) (x y : Fin 3 → Profile d)
    (hA : Over n (x 0)) (hx : ∀ i j, 0 ≤ B.form (x i) (unitAt j))
    (hy : ∀ i j, 0 ≤ B.form (unitAt j) (y i))
    (hp : ∀ i, 0 < B.form (x i) (y i))
    (ho : ∀ i j, i ≠ j → B.form (x i) (y j) = 0) :
    ∃ a b : Fin 3 → Profile d, (∀ i, Over n (a i) ∧ Over n (b i)) ∧
      (∀ i j, Same (B.form (x i) (unitAt j)) (B.form (a i) (unitAt j))) ∧
      (∀ i j, Same (B.form (unitAt j) (y i)) (B.form (unitAt j) (b i))) ∧
      (∀ i, 0 < B.form (a i) (b i)) ∧
      ∀ i j, i ≠ j → B.form (a i) (b j) = 0 := by
  let P : Plan B := ⟨fun i => B.pinned (x i),fun i => B.flip.pinned (y i),x,y,
    fun _ => B.pin_good hn _,fun _ => B.flip.pin_good hn _,
    fun _ => B.pin_self _,fun _ => B.flip.pin_self _,ho⟩
  obtain ⟨a,b,ha,hb,h⟩ := P.approximate hn hA
  have ht : ∀ᶠ m in atTop, ∀ i, 0 < B.form (a i m) (b i m) :=
    Filter.eventually_all.mpr fun i =>
      (B.limit (ha i).2 (hb i).2).eventually (Ioi_mem_nhds (hp i))
  have hu : ∀ᶠ m in atTop, ∀ i j, Same (B.form (x i) (unitAt j)) (B.form (a i m) (unitAt j)) :=
    Filter.eventually_all.mpr fun i => B.eventual_sign (ha i) (hx i)
  have hv : ∀ᶠ m in atTop, ∀ i j, Same (B.form (unitAt j) (y i)) (B.form (unitAt j) (b i m)) :=
    Filter.eventually_all.mpr fun i => B.flip.eventual_sign (hb i) (hy i)
  obtain ⟨m,hp',hu',hv'⟩ := (ht.and (hu.and hv)).exists
  exact ⟨fun i => a i m,fun i => b i m,fun i => ⟨((ha i).1 m).2,((hb i).1 m).2⟩,
    hu',hv',hp',fun i j hij => h _ _ hij m⟩

end Pairing
end RankCompetition.NR01.Transfer.Scale
