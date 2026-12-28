module

public import StructureCompetition.SevenMarks.Centered

/-! SEVEN-MARK-MAX §3. The full ambient degree-44 neighborhood, including translation and leading scale. -/
@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

variable {d : Data} {m n : Marking}

theorem normalize44 {p : ℝ[X]} (d : p.natDegree = 44) :
    let z := taylor (shift44 (rows44 p)) (monicAt 44 p)
    z.Monic ∧ z.natDegree = 44 ∧ z.coeff 43 = 0 ∧
      taylor (-shift44 (rows44 p)) (C ((rows44 p) 44)*z) = p := by
  have nz : p ≠ 0 := by intro eq;simp [eq] at d
  have top : p.coeff 44 ≠ 0 := by rw [←d,coeff_natDegree];exact leadingCoeff_ne_zero.mpr nz
  obtain ⟨m,k⟩ := monicAt_row d (by decide)
  let q := monicAt 44 p
  have one : q.coeff 44 = 1 := monicAt_coeff top
  have sh : shift44 (rows44 p) = -(q.coeff 43)/44 := by
    change -(p.coeff 43/p.coeff 44)/44 = _
    rw [show q = monicAt 44 p from rfl,monicAt,coeff_C_mul]
    ring
  refine ⟨(leadingCoeff_taylor ..).trans m,(natDegree_taylor ..).trans k,?_,?_⟩
  · rw [translated_row (show q.natDegree ≤ 44 from k.le),sh]
    rw [show 44-43+1 = 2 from rfl,Finset.sum_range_succ,Finset.sum_range_succ,
      Finset.sum_range_zero,Nat.zero_add,Nat.choose_self,show 1+43=44 from rfl,
      Nat.choose_succ_self_right 43,one]
    push_cast
    ring
  rw [taylor_mul,taylor_C,taylor_taylor,neg_add_cancel,taylor_zero,monicAt,
    show rows44 p 44 = p.coeff 44 from rfl,←mul_assoc,←map_mul,
    mul_inv_cancel₀ top,map_one,one_mul]

theorem Data.center_target (d : Data) (hh : d.P.h ≠ 0) :
    rows44 d.Y 44 ≠ 0 ∧ toTarget (rows44 d.Y) = d.ordinary := by
  obtain ⟨m,k,c⟩ := d.centered hh
  have one : d.Y.coeff 44 = 1 := by rw [←k,m.coeff_natDegree]
  have zz : shift44 (rows44 d.Y) = 0 := by
    change -(d.Y.coeff 43/d.Y.coeff 44)/44 = 0
    rw [c,zero_div,neg_zero,zero_div]
  refine ⟨show d.Y.coeff 44 ≠ 0 from one.trans_ne one_ne_zero,?_⟩
  rw [translated_target k,zz,taylor_zero,monicAt,one,inv_one,map_one,one_mul]
  rfl

def Data.ambient (d : Data) (m n : Marking) (f : AllRows → Source) (x : AllRows) :=
  x 44 ≠ 0 ∧ AnalyticAt ℝ f x ∧ d.validChart (side m) (side n) (f x) ∧
  ∀ p : ℝ[X], p.natDegree = 44 → rows44 p = x →
    taylor (-shift44 x) (C (x 44)*(d.evaluateChart (side m) (side n) (f x)).Y) = p ∧
      ∃ S, Program initial 7 S ∧ p ∈ S

theorem Data.realSection.ambient {g : Target → Source} {x : AllRows}
    (h : d.realSection m n g (toTarget x)) (hx : x 44 ≠ 0) :
    d.ambient m n (g ∘ toTarget) x := by
  obtain ⟨an,ok,eq,R,prog,out⟩ := h
  refine ⟨hx,an.comp (target_analytic x hx),ok,?_⟩
  rintro p deg rfl
  let u := g (toTarget (rows44 p))
  let e := d.evaluateChart (side m) (side n) u
  have hp : e.P.h ≠ 0 := ok.2
  change e.ordinary = toTarget (rows44 p) at eq
  rw [translated_target deg] at eq
  obtain ⟨mon,k,c,id⟩ := normalize44 deg
  have equal := Data.equal_target hp mon k c eq
  have ed : taylor (-shift44 (rows44 p)) (C (rows44 p 44) * e.Y) = p := by
    rw [equal]
    exact id
  refine ⟨ed,_,prog.translate (-shift44 (rows44 p)),?_⟩
  exact ⟨_,mul_C_mem (rows44 p 44) out,ed⟩

theorem Data.full.ambientSection (h : d.full m n) (hh : d.P.h ≠ 0) :
    ∃ f : AllRows → Source, f (rows44 d.Y) = centerPoint m n ∧
      ∀ᶠ x in 𝓝 (rows44 d.Y), d.ambient m n f x := by
  obtain ⟨g,center,near⟩ := h.localSection hh
  obtain ⟨nz,eq⟩ := d.center_target hh
  refine ⟨g ∘ toTarget,by rw [Function.comp_apply,eq,center],?_⟩
  rw [←eq] at near
  have openHead : IsOpen {x : AllRows | x 44 ≠ 0} :=
    isOpen_ne_fun (continuous_apply _) continuous_const
  filter_upwards [(target_analytic _ nz).continuousAt.eventually near,
    openHead.eventually_mem nz] with x hs hx
  exact hs.ambient hx

theorem simultaneous {ι : Type} [Finite ι] (p q : ι → Marking)
    (hh : d.P.h ≠ 0) (full : ∀ i, d.full (p i) (q i)) :
    ∃ (f : ι → AllRows → Source) (U : Set AllRows),
      IsOpen U ∧ rows44 d.Y ∈ U ∧
      ∀ i, f i (rows44 d.Y) = centerPoint (p i) (q i) ∧
        ∀ x ∈ U, d.ambient (p i) (q i) (f i) x := by
  choose f eq h using fun i => (full i).ambientSection hh
  have all := Filter.eventually_all.mpr h
  obtain ⟨U,sub,op,mem⟩ := mem_nhds_iff.mp all
  exact ⟨f,U,op,mem,fun i => ⟨eq i,fun x hx => sub hx i⟩⟩

end
end StructureCompetition.SevenMarks
