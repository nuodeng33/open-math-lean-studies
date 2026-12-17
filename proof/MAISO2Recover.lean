module

public import MAISO2ShiftGrid

@[expose] public section

/-! Fold adaptive searches over coordinate × shift. A terminal label
vector need only admit a good continuation on its compatibility fiber;
there is no requirement that any individual comparison be noiseless. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)] {Q I : Type} [Fintype I]
variable {ζ : ℝ} {n : ℕ} {g : Payoff Q K}


variable {C : Type} [Fintype C] {h b B : ℝ}

abbrev Signal (C : Type) (K : G → Type) := C → ∀ i, Table (K i) → ℝ

def consistent (X : Signal C K) (H : Premise Q K) (s : Finset (C × Fin 3))
    (l : C × Fin 3 → Bin h) : Premise Q K :=
  fun π i x => H π i x ∧ ∀ d ∉ s, labels h (X d.1 i x) d.2 (l d)

omit [Fintype G] in
theorem recover (X : Signal C K) (H : Premise Q K) (cuts : C → ℝ → Q)
    (hz : ζ ∈ Ico (0:ℝ) (1/2)) (hb : 0 < b) (bu : b ≤ 1)
    (hh : 0 < h) (hB : 0 ≤ B)
    (ho : ∀ π i x, H π i x → ∀ c, |X c i x| ≤ 1 ∧ compares (X c i x) (cuts c) π ζ b h)
    (n m : ℕ)
    (ha : ∀ l : C × Fin 3 → Bin h, guarantees (consistent X H ∅ l) ζ m B) :
    guarantees H ζ (m + Fintype.card (C × Fin 3) * n)
      (B + (Fintype.card (C × Fin 3):ℝ) * (decay b ^ n * bins h)) := by
  have hd : 0 ≤ decay b := by unfold decay; nlinarith
  have go (s : Finset (C × Fin 3)) (l : C × Fin 3 → Bin h) :
      guarantees (consistent X H s l) ζ (m+s.card*n)
        (B + (s.card:ℝ) * (decay b ^ n * bins h)) := by
    induction s using Finset.induction_on generalizing l with
    | empty => simpa using ha l
    | @insert d s hds ih =>
      let P : Bin h → Premise Q K := fun j => consistent X H s (Function.update l d j)
      have hu (π : Policy Q) (i : G) (x : Table (K i)) (ha : consistent X H (insert d s) l π i x)
          (j : Bin h) (hj : labels h (X d.1 i x) d.2 j) : P j π i x := by
        refine ⟨ha.1,?_⟩
        intro e he
        by_cases hed : e = d
        · subst e; rw [Function.update_self]; exact hj
        · rw [Function.update_of_ne hed]
          exact ha.2 e (by simp [hed,he])
      rw [Finset.card_insert_of_notMem hds,Nat.succ_mul,Nat.cast_add,Nat.cast_one,
          add_mul,one_mul,← add_assoc,← add_assoc]
      nth_rw 2 [show (bins h:ℝ) = (Fintype.card (Bin h):ℝ) by rw [Fintype.card_fin]]
      refine ordered_search (P:=P) hz hb bu (by positivity) (fun j => ih _)
        (fun j => cuts d.1 (boundary h d.2 j.val))
        (fun j => cuts d.1 (boundary h d.2 (j.val+1))) n _ ?_
      intro π i x he
      by_cases hf : far h (X d.1 i x) d.2
      · obtain ⟨hx,hc⟩ := ho π i x he.1 d.1
        obtain ⟨j,hj⟩ := actual_bin hh hx d.2
        exact Or.inr ⟨j,hu π i x he j (fun _ => hj),
          solid_grid hh hf j (fun _ => hj) _ π hc⟩
      · exact Or.inl fun j => hu π i x he j (fun h' => (hf h').elim)
  let l : C × Fin 3 → Bin h := fun _ => Classical.arbitrary _
  obtain ⟨g,hg,hg'⟩ := go Finset.univ l
  refine ⟨g,hg,?_⟩
  intro π i x hi
  exact hg' π i x ⟨hi, fun e he => (he (Finset.mem_univ e)).elim⟩

#print axioms recover

def faithful (i : G) (x : Table (K i)) : Report K :=
  (i,fun j => if e : j = i then e.symm ▸ x else zeroTable _)

theorem recover_report [Nonempty G] (X : Signal C K) (S : Law Q K) (cuts : C → ℝ → Q)
    (hz : ζ ∈ Ico (0:ℝ) (1/2)) (hb : 0 < b) (bu : b ≤ 1)
    (hh : 0 < h) (hB : 0 ≤ B)
    (ho : ∀ π i x, (π,x) ∈ S i → ∀ c, |X c i x| ≤ 1 ∧ compares (X c i x) (cuts c) π ζ b h)
    (hs : viable S) (n : ℕ)
    (hi : ∀ π i x, (π,x) ∈ S i → ∀ π' j y, (π',y) ∈ S j →
        (∀ c, |X c i x-X c j y| ≤ h) → cost j y (faithful i x) ≤ B) :
    R S ζ (Fintype.card (C × Fin 3) * n)
      ≤ B + (Fintype.card (C × Fin 3):ℝ) * (decay b ^ n * bins h) := by
  let H : Premise Q K := fun π i x => (π,x) ∈ S i
  apply csInf_le (ceil_bdd hs hz _)
  rw [← Nat.zero_add (Fintype.card (C × Fin 3) * n)]
  refine recover X H cuts hz hb bu hh hB ho n 0 ?_
  intro l
  by_cases he : ∃ π i x, consistent X H ∅ l π i x
  · obtain ⟨π,i,x,hx⟩ := he
    let μ : Randomized K := ⟨Measure.dirac (faithful i x),inferInstance⟩
    refine ⟨_,Plan.stop 0 μ,?_⟩
    intro π' j y hy
    change E μ j y ≤ B
    rw [E,show μ.val = Measure.dirac (faithful i x) by rfl,integral_dirac]
    apply hi π i x hx.1 π' j y hy.1
    intro c
    exact same_bin hh (fun t => l (c,t)) (fun t => hx.2 (c,t) (by simp))
      (fun t => hy.2 (c,t) (by simp))
  · let μ : Randomized K :=
      ⟨Measure.dirac ((Classical.arbitrary G,fun i => zeroTable _) : Report K),inferInstance⟩
    exact ⟨_,Plan.stop 0 μ,fun π i x hx => (he ⟨π,i,x,hx⟩).elim⟩

#print axioms recover_report

end
end MAIS.O2.Radius
