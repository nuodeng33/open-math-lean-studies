module

public import MAISO2Discretize

@[expose] public section

/-! The explicit grid comparisons shrink on both sides. Thus every
strict inequality is certified by some finite game's error interval,
without assuming that equality at the threshold is decidable. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]

variable {Q : Type}
open MAIS.O2.Sparse
variable {P B : Type} [Fintype P] [Fintype B] {W : B → Type} [∀ b, Fintype (W b)]
variable {A : MatrixData K P W} {N : Family K} {δ ζ : ℝ}

abbrev ColSeq (K : G → Type) (P : Type) [Fintype P] (W : B → Type) :=
   ∀ k : ℕ, ∀ i, Finset (Policy (GridQ P (k+1) W) × Table (K i))
abbrev DataSeq (K : G → Type) := ℕ → ∀ i, Finset (Table (K i))

def meshV (k : ℕ) : ℝ := 1/((k+1:ℕ):ℝ)
def low (P : Type) [Fintype P] (δ : ℝ) (n : ℕ) (k : ℕ) (V : ℝ) :=
  V - meshV k - n*(hGrid P (k+1)/(δ+hGrid P (k+1)))
def high (n k : ℕ) (V : ℝ) := V + ((n:ℝ)+1)*meshV k

theorem comparison (P : Type) [Fintype P] (n : ℕ) (hd : 0 < δ) (r : ℝ) (V : ℕ → ℝ)
    (h : ∀ k, low P δ n k (V k) ≤ r ∧ r ≤ high n k (V k)) :
    Tendsto V atTop (𝓝 r) ∧
    ∀ t, (r < t ↔ ∃ k, high n k (V k) < t) ∧ (t < r ↔ ∃ k, t < low P δ n k (V k)) := by
  have hv : Tendsto meshV atTop (𝓝 (0:ℝ)) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 1)
  have hh : Tendsto (fun k => hGrid P (k+1)) atTop (𝓝 (0:ℝ)) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 * (Fintype.card P : ℝ))).comp (tendsto_add_atTop_nat 1)
  have hb : Tendsto (fun k => hGrid P (k+1)/(δ+hGrid P (k+1))) atTop (𝓝 (0:ℝ)) := by
    have hnz : δ + (0 : ℝ) ≠ 0 := by simpa using hd.ne'
    have ht := hh.div (tendsto_const_nhds (x:=δ) |>.add hh) hnz
    rw [zero_div] at ht
    convert ht using 1
  have hn := hv.const_mul ((n:ℝ)+1)
  have hn' := hb.const_mul (n:ℝ)
  have hl : Tendsto (fun k => r-((n:ℝ)+1)*meshV k) atTop (𝓝 r) := by
    simpa using (tendsto_const_nhds (x:=r) |>.sub hn)
  have hu : Tendsto (fun k => r+meshV k+n*(hGrid P (k+1)/(δ+hGrid P (k+1))))
      atTop (𝓝 r) := by
    simpa using ((tendsto_const_nhds (x:=r) |>.add hv).add hn')
  have ht : Tendsto V atTop (𝓝 r) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu ?_ ?_
    · intro k
      have hc := (h k).2
      unfold high at hc
      linarith
    · intro k
      have hc := (h k).1
      unfold low at hc
      linarith
  have hup : Tendsto (fun k => high n k (V k)) atTop (𝓝 r) := by
    simpa [high] using ht.add hn
  have hlo : Tendsto (fun k => low P δ n k (V k)) atTop (𝓝 r) := by
    simpa [low] using (ht.sub hv).sub hn'
  refine ⟨ht,?_⟩
  intro t
  exact ⟨⟨fun h' => (hup.eventually (gt_mem_nhds h')).exists,
    by rintro ⟨k,hk⟩; exact (h k).2.trans_lt hk⟩,
    ⟨fun h' => (hlo.eventually (lt_mem_nhds h')).exists,
    by rintro ⟨k,hk⟩; exact hk.trans_le (h k).1⟩⟩

theorem game_limit [Nonempty G] [Nonempty P] (ha : active N)
    (hw : normalized N A) (hd : 0 < δ) :
    ∃ (C : ColSeq K P W) (D : DataSeq K),
    (∀ k i, Mesh (finiteLaw N A δ (Nat.succ_pos k) i) (meshV k) (C k i)) ∧
    (∀ k i, Mesh univ (meshV k) (D k i)) ∧
    ∀ ζ ∈ Ico (0:ℝ) (1/2), ∀ n : ℕ,
      let V := fun k => Vgame (C k) (D k) ζ n
      let r := R (experiment N A δ) ζ n
      Tendsto V atTop (𝓝 r) ∧ ∀ t, (r < t ↔ ∃ k, high n k (V k) < t) ∧
        (t < r ↔ ∃ k, t < low P δ n k (V k)) := by
  choose C D hc hd' hg using fun k =>
    finite_game ha hw hd (Nat.succ_pos k) (by unfold meshV; positivity : 0 < meshV k)
  exact ⟨C,D,hc,hd',fun ζ hz n =>
    comparison P n hd _ (fun k => Vgame (C k) (D k) ζ n) (fun k => hg k ζ hz n)⟩

#print axioms game_limit

end
end MAIS.O2.Radius
