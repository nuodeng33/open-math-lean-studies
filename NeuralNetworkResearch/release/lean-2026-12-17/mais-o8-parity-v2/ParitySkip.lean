import ParityRobust

/-! Read the donor's skipped prefix quantity in the actual price-coin
    parametrization. A tie never has the exceptional top weight. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Mixed Finset
abbrev Choice := Length827Bridge.Mask

def charge (m : Choice) (f : Axis) (j : ℕ) : ℤ :=
  let k := 12*(j+1)
  let x := 255+5*(j+1)
  if m k x then 0 else Length827Grid.term f k (if k < x then -1 else 1) x

def omission (m : Choice) (f : Axis) (i : Site) :=
  if H i = 0 then (if m (c i) (p i) then 0 else cell f i) else (0:ℤ)

theorem skip_sum (m : Choice) (f : Axis) (n : ℕ) :
    Length827Bridge.skipped f m n = ∑ j ∈ range n, charge m f j := by
  induction n with
  | zero => simp [Length827Bridge.skipped]
  | succ n ih => rw [Length827Bridge.skipped,sum_range_succ,ih];rfl

def ties : Finset Site := univ.filter (fun i => H i = 0)

theorem tie_mem {i : Site} : i ∈ ties ↔ H i = 0 := by
  simp only [ties,mem_filter,mem_univ,true_and]

theorem tie_index {i : Site} (hi : H i = 0) :
    c i = 12*(c i/12-1+1) ∧ p i = 255+5*(c i/12-1+1) ∧ c i/12-1 < 68 ∧ c i ≠ L := by
  obtain ⟨h1,h2,h3,h4,_⟩ := encoded i
  obtain ⟨j,hj,hj',hc,hp⟩ := (Length827Grid.tie_iff (c i) (p i)).mp ⟨h2,h3,h1,h4.symm,hi⟩
  unfold L at *
  omega

attribute [local irreducible] ties

theorem omitted_charge (m : Choice) (f : Axis) {i : Site} (hi : H i = 0) :
    omission m f i = charge m f (c i/12-1) := by
  obtain ⟨hc,hp,_,_⟩ := tie_index hi
  rw [omission,if_pos hi,cell,if_pos hi.ge]
  unfold charge
  dsimp only
  rw [← hc,← hp,labelZ]
  rcases lt_or_gt_of_ne (encoded i).2.2.2.1 with h|h <;> rw [if_pos h,if_neg h.not_gt]

theorem omitted_sum (m : Choice) (f : Axis) :
    ∑ i : Site, omission m f i = Length827Bridge.skipped f m 68 := by
  have h : ∑ i : Site, omission m f i = ∑ i ∈ ties, omission m f i := by
    symm
    apply sum_subset (subset_univ _)
    intro i _ hn
    rw [omission,if_neg (mt tie_mem.mpr hn)]
  rw [h,skip_sum]
  apply sum_bij (fun i _ => c i/12-1)
  · exact fun _ hi => mem_range.mpr (tie_index (tie_mem.mp hi)).2.2.1
  · intro i hi j hj he
    obtain ⟨hc,hp,_⟩ := tie_index (tie_mem.mp hi)
    obtain ⟨hc',hp',_⟩ := tie_index (tie_mem.mp hj)
    obtain ⟨h1,h2,h3,h4,_⟩ := encoded i
    exact (encoding_bijective _ _ h1 h2 h3 h4).unique ⟨rfl,rfl⟩ ⟨by omega,by omega⟩
  · intro j hj
    have hj' := mem_range.mp hj
    obtain ⟨h1,h2,h3,h4,h5⟩ := (Length827Grid.tie_iff (12*(j+1)) (255+5*(j+1))).mpr
      ⟨j+1,by omega,by omega,rfl,rfl⟩
    obtain ⟨i,hp,hc⟩ := (encoding_bijective _ _ h3 h1 h2 h4.symm).exists
    refine ⟨(i : Site),tie_mem.mpr ?_,by omega⟩
    rw [H,hp,hc];exact h5
  · exact fun i hi => omitted_charge m f (tie_mem.mp hi)

end MAIS.CoinLine.Parity.Original
