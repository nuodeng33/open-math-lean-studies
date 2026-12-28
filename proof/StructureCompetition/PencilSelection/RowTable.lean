module

public import StructureCompetition.PencilSelection.Pivots

/-!
# Coordinates on a product-space quotient

A table consists of a subspace of old readouts followed by a list
of new columns. Rows that vanish on the old space and take arbitrary
prescribed values on the columns can be chosen continuously along
the moving data. The last column is stored first.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

structure Table where
  base : Reg
  cols : List ℝ[X]

def Table.space (D : Table) : Reg := D.cols.foldr (fun p S => augment S p) D.base

def Table.push (D : Table) (p : ℝ[X]) : Table := ⟨D.base,p::D.cols⟩

def Table.reads (D : Table) (r : PolyRow) (c : List ℝ) : Prop :=
  (∀ f ∈ D.base, r f = 0) ∧ D.cols.map r = c

def RowLimit (r : ℕ → PolyRow) (l : PolyRow) : Prop :=
  ∀ {p f}, CoeffLimit p f → Tendsto (fun n => r n (p n)) atTop (𝓝 (l f))

structure Fitted (B : ℕ → Table) (D : Table) (ds : List ℕ) : Prop where
  track : Tracked (fun n => (B n).space) D.space ds
  fit : ∀ c : List ℝ, c.length = D.cols.length →
    ∃ (r : ℕ → PolyRow) (l : PolyRow), (∀ᶠ n in atTop, (B n).reads (r n) c) ∧
      D.reads l c ∧ RowLimit r l

variable {U : ℕ → Reg} {S : Reg} {B : ℕ → Table} {D : Table} {ds : List ℕ} {d : ℕ}
  {p : ℕ → ℝ[X]} {f : ℝ[X]} {r l : PolyRow} {c : List ℝ}

lemma Table.push_space (T : Table) (x : ℝ[X]) :
    (T.push x).space = augment T.space x := rfl

lemma Table.base_le (T : Table) : T.base ≤ T.space := by
  obtain ⟨V,cs⟩ := T
  induction cs with
  | nil => exact le_rfl
  | cons _ _ ih => exact ih.trans le_sup_left

lemma Table.col_mem (T : Table) (h : f ∈ T.cols) : f ∈ T.space := by
  obtain ⟨V,cs⟩ := T
  change f ∈ cs at h
  induction cs with
  | nil => simp at h
  | cons a t ih =>
    rcases List.mem_cons.mp h with rfl|ht
    · exact new_mem _ _
    exact old_mem (ih ht)

def adjust (r l : PolyRow) (f : ℝ[X]) (b : ℝ) : PolyRow := r+(b-r f) • l

lemma adjust_apply (r l : PolyRow) (f : ℝ[X]) (b : ℝ) (g : ℝ[X]) :
    adjust r l f b g = r g+(b-r f)*l g := by
  simp only [adjust,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]

lemma Table.reads.push (h : D.reads r c) (hl : DualTo D.space f l) (b : ℝ) :
    (D.push f).reads (adjust r l f b) (b::c) := by
  have he (x : ℝ[X]) (hx : x ∈ D.space) : adjust r l f b x = r x := by
    rw [adjust_apply,hl.2 x hx,mul_zero,add_zero]
  refine ⟨fun x hx => (he x (D.base_le hx)).trans (h.1 x hx),?_⟩
  change (f::D.cols).map (adjust r l f b) = b::c
  rw [List.map_cons,adjust_apply,hl.1,mul_one,add_sub_cancel,
    show D.cols.map (adjust r l f b) = D.cols.map r from
      List.map_congr_left fun _ hx => he _ (D.col_mem hx),h.2]

theorem fitted_base (h : Tracked U S ds) :
    Fitted (fun n => ⟨U n,[]⟩) ⟨S,[]⟩ ds := by
  refine ⟨h,?_⟩
  intro c hc
  have hnil := List.eq_nil_of_length_eq_zero hc
  subst c
  exact ⟨fun _ => 0,0,Eventually.of_forall fun _ => ⟨fun _ _ => rfl,rfl⟩,
    ⟨fun _ _ => rfl,rfl⟩,fun _ => tendsto_const_nhds⟩

theorem Fitted.push (h : Fitted B D ds) (hp : CoeffLimit p f)
    (hf : f ∉ D.space) (hv : Pivots (augment D.space f) (d::ds)) :
    Fitted (fun n => (B n).push (p n)) (D.push f) (d::ds) := by
  have ht := h.track
  have hs := ht.stable
  refine ⟨⟨hs.extend hp hf,hv,ht.size.extend hf,?_⟩,?_⟩
  · filter_upwards [ht.sizes,hs.fresh hp hf] with n hd hn
    exact hd.extend hn
  rintro (_|⟨a,c⟩) hc
  · simp [Table.push] at hc
  obtain ⟨r,l,hr,hl,ht⟩ := h.fit c (Nat.succ.inj hc)
  obtain ⟨k,j,hk,hj,hu⟩ := hs.dual hp hf
  refine ⟨fun n => adjust (r n) (k n) (p n) a,adjust l j f a,
    ?_,hl.push hj a,?_⟩
  · filter_upwards [hr,hk] with n hm hn
    exact hm.push hn a
  · intro q g hq
    simp only [adjust_apply]
    exact (ht hq).add ((tendsto_const_nhds.sub (ht hp)).mul (hu hq))

theorem Fitted.step (h : Fitted B D ds) (hp : CoeffLimit p f)
    (hd : f.natDegree = d) (hpos : 0 < d) (hne : d ∉ ds) :
    Fitted (fun n => (B n).push (p n)) (D.push f) (d::ds) := by
  have hf : f ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at hd
    exact hpos.ne hd
  exact h.push hp (h.track.pivots.outside hf (by rwa [hd]))
    (h.track.pivots.extend hd hne)

end
end StructureCompetition.PencilSelection
