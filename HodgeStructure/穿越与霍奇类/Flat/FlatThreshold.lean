import FlatPrefix

open PowerSeries Finset SpectralMenu StructureCompetition SupportChoice
open scoped Classical PowerSeries.WithPiTopology
noncomputable section
namespace FlatMotion

variable {M N L e j k : ℕ} (F : Fin M → Finset (Fin N)) (b : ℕ)

/-- Extra precision is counted one coefficient at a time. -/
def passes (a : ℕ) (p : Run e) (i : Fin N) : Prop :=
  (↑((b+1)*((muls F i).card*e) + a) : ℕ∞) ≤ order (test F b p.val i)

theorem baseline (p : Run e) (i : Fin N) : passes F b 0 p i := by
  rw [passes, Nat.add_zero, price]
  calc
    _ = ∑ _ ∈ muls F i, (e : ℕ∞) := by rw [sum_const,nsmul_eq_mul,Nat.cast_mul]
    _ ≤ _ := sum_le_sum (fun _ _ => nat_le_order _ e (before p.property _))

theorem strict (a : ℕ) (ha : 0 < a) (p : Run e) (i : Fin N)
    (h : passes F b a p i) : deeper F b p.val e 1 i := by
  by_contra bad
  rw [deeper,price] at bad
  have hlt := lt_of_not_ge bad
  obtain ⟨v,hv,_⟩ := ENat.le_natCast_iff.mp hlt.le
  rw [hv,ENat.natCast_lt_natCast] at hlt
  unfold passes at h
  rw [test,order_pow,order_prod] at h
  unfold muls at hv
  rw [hv,nsmul_eq_mul,← Nat.cast_mul,ENat.natCast_le_natCast] at h
  have ht := Nat.mul_le_mul_left (b+1) (Nat.le_of_lt_succ hlt)
  omega

variable (A : Fin L → Finset (Fin N))

def hit (a : ℕ) (p : Run e) (u : Fin L) : Prop :=
  ∀ i ∈ A u, passes F b a p i

theorem hit_closed (a : ℕ) (u : Fin L) : IsClosed {p : Run e | hit F b A a p u} := by
  have h : {p : Run e | hit F b A a p u} =
      ⋂ i, ⋂ (_ : i ∈ A u), ⋂ m, ⋂ (_ : m < (b+1)*((muls F i).card * e) + a),
      {p : Run e | coeff m (test F b p.val i) = 0} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, hit, passes, nat_le_order_iff]
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_iInter fun m => isClosed_iInter fun _ =>
      isClosed_eq ((PowerSeries.WithPiTopology.continuous_coeff ℂ m).comp
        ((test_cont F b i).comp continuous_subtypeVal)) continuous_const

theorem hit_menu (hM : 0 < M) (he : 0 < e) (hj : 0 < j) (a : ℕ) :
    Covers (hit (e := e) F b A a) j ↔ a = 0 ∨ Covers (meets F b A) j := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact .inl ha
    right
    apply (same_menu F b A hM he (Nat.one_pos) j).mp
    obtain ⟨T,ht,hc,hs⟩ := h
    refine ⟨T,ht,hc,fun l => ?_⟩
    obtain ⟨p,hp,hh⟩ := hs l
    exact ⟨p,hp,fun i hi => strict F b a (by omega) p i (hh i hi)⟩
  · rintro (rfl | h)
    · let p := slower he 0
      exact ⟨{p},singleton_nonempty _,by simpa, fun l =>
        ⟨p,mem_singleton_self _,fun i _ => baseline _ _ _ _⟩⟩
    · rw [menu F b A hM] at h
      obtain ⟨T,ht,hc,hs⟩ := h
      let g := fun r : Fin M => slower he (slope r)
      refine ⟨T.image g,ht.image _,card_image_le.trans hc,fun l => ?_⟩
      obtain ⟨r,hr,hh⟩ := hs l
      refine ⟨g r,mem_image_of_mem _ hr,fun i hi => ?_⟩
      have hv : fixed F b (g r).val i :=
        (fixed_iff _ _ _ _).mpr ⟨r,hh hi,sub_self _⟩
      unfold passes
      rw [show test F b (g r).val i = 0 from hv,order_zero]
      exact le_top

/-- No fixed finite jet depth, even with any prescribed positive order
of the input, can replace the next coefficient uniformly in b. -/
theorem change (hM : 0 < M) (he : 0 < e) (hj : 0 < j) (a : ℕ)
    (hF : ∀ i k, F i ⊆ F k → i = k) :
    Intrinsic (hit (e := e) F b F a) j (if a = 0 ∨ M ≤ j then 0 else 1) ∧
    Nonempty (ConnectedComponents (robustLocus
      (out (axes (hit (e := e) F b F a))))) ∧
    Nonempty (ConnectedComponents (stableCore
      (out (axes (hit (e := e) F b F a))))) := by
  let _ : Nonempty (Run e) := ⟨slower he 0⟩
  refine ⟨intrinsic_of_iff _ hM hj (hit_closed F b F a) ?_,axes_components _⟩
  rw [hit_menu F b F hM he hj, separated F b hM hF]

/-- All k-subsets. The sharp jump costs exactly a binomial coefficient. -/
theorem jump (h : k ≤ N) (he : 0 < e) (hj : 0 < j) (a : ℕ) :
    Intrinsic (hit (e := e) (layer N k) b (layer N k) a) j
      (if a = 0 ∨ N.choose k ≤ j then 0 else 1) :=
  (change _ b (Nat.choose_pos h) he hj a incomparable).1

end FlatMotion
end