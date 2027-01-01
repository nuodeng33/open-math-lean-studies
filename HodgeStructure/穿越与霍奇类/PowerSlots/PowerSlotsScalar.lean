import PowerSlotsGraphs

namespace PowerSlots

variable {I J K : Type} [Field K] [CharZero K] [DecidableEq I]
  {T : Box I J K →ₗ[K] Box I J K}

theorem axis_scaled (h : Locked T) (i : I) (j : J) (a : K) :
    T (Pi.single i a, 0) = ((T (0,fun _ => 1)).2 j) • (Pi.single i a, 0) := by
  let c := (T (0,fun _ => 1)).2 j
  have hz : (T (Pi.single i a,0)).2 = 0 := by
    ext k
    exact (graph_cross h i k (fun _ => a)).1
  have he : (T (Pi.single i a,0)).1 = c • Pi.single i a := by
    have hu := (graph_cross h i j (fun _ => 1)).2
    have scale : ((Pi.single i a : I → K), (0:J → K)) =
        a • ((Pi.single i (1:K) : I → K), (0:J → K)) := by
      ext k <;> simp [Pi.single_apply]
    rw [scale, map_smul, Prod.smul_fst,hu]
    ext k
    simp [Pi.single_apply,c,mul_comm]
  exact Prod.ext he (by simp [hz])

theorem graph_scalar [Fintype I] (h : Locked T) (i : I) (j : J) :
    ∃ c : K, ∀ z, T z = c • z := by
  let c := (T (0,fun _ => 1)).2 j
  have he (x : I → K) : T (x,0) = c • (x,0) := by
    have hw : (x,(0:J → K)) = ∑ r, (Pi.single r (x r),(0:J → K)) := by
      apply Prod.ext
      · simp [Prod.fst_sum, sum_units]
      simp [Prod.snd_sum]
    rw [hw,map_sum,Finset.smul_sum]
    exact Finset.sum_congr rfl (fun r _ => axis_scaled h r j _)
  have hf (y : J → K) : T (0,y) = c • (0,y) := by
    refine Prod.ext ?_ ?_
    · simpa using (show (T (0,y)).1 = 0 from h.1 y)
    ext k
    have hb := congrFun (graph_cross h i k y).2 i
    rw [he] at hb
    simpa using hb.symm
  refine ⟨c, ?_⟩
  rintro ⟨x,y⟩
  have ht := map_add T (x,0) (0,y)
  rw [he,hf,← smul_add] at ht
  simpa using ht

end PowerSlots
