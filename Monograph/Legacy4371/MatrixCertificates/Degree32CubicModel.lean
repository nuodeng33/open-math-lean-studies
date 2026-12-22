module

public import MatrixCertificates.Degree32CubicChart

@[expose] public section

/-! A single dyadic certificate suffices for the full coefficient neighborhood
of a sparse target, including variations in the leading coefficient. -/
namespace MultiplicationBudget.Cubic32
open MatrixCertificates.Dyadic Polynomial
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

structure Box where
  center : Fin 35 → ℤ
  slot : Fin 35 → Option (Fin 33)
  radius : ℤ

noncomputable def scaled (a : ℤ) : ℝ := (a : ℝ)/(scale : ℝ)
def cp (d : Box) (k : Fin 35) := I.point (d.center k)
noncomputable def domain (d : Box) := {w : V 33 | ∀ j, |w j| ≤ scaled d.radius}
def inputJet (d : Box) (k : Fin 35) : Jet 33 :=
  let c : Jet 33 := ⟨cp d k, fun _=>0⟩
  match d.slot k with
  | none => c
  | some j => c + ⟨⟨-d.radius,d.radius⟩,fun i => if i=j then 1 else 0⟩

noncomputable def par (d : Box) (w : V 33) (k : Fin 35) : ℝ :=
  match d.slot k with
  | none => scaled (d.center k)
  | some j => scaled (d.center k) + w j

theorem input_cover (d : Box) (k : Fin 35) :
    Covers (domain d) (inputJet d k) (fun w=>par d w k) := by
  have cc := @Covers.const 33 (domain d) _ _ (I.mem_point (d.center k))
  cases h : d.slot k with
  | none => simpa only [inputJet,par,h,cp,scaled] using cc
  | some j =>
    have hr : ∀ w ∈ domain d, (⟨-d.radius,d.radius⟩ : I).Mem (w j) := by
      intro w hw
      obtain ⟨lo,hi⟩ := abs_le.mp (hw j)
      have hs := I.scale_pos
      have l : -(d.radius : ℝ) / (scale : ℝ) ≤ w j := by simpa only [scaled,neg_div] using lo
      exact ⟨by simpa [mul_comm] using (div_le_iff₀ hs).mp l,
             by simpa [mul_comm] using (le_div_iff₀ hs).mp hi⟩
    simpa only [inputJet,par,h,cp,scaled] using cc.add (Covers.param j hr)

theorem system_cover (d : Box) (i : Fin 33) :
    Covers (domain d) (chart (inputJet d) i) (fun w=>chart (par d w) i) := by
  let params (k : Fin 35) : V 33 → ℝ := fun w => par d w k
  have h := chart_rel (Covers (domain d)) Covers.zero Covers.one
    (fun {_ _ _ _} hu hv => hu.add hv) (fun {_ _ _ _} hu hv => hu.mul hv)
    (inputJet d) params (input_cover d) i
  have eq : chart params i = (fun w => chart (par d w) i) := by
    funext w
    exact chart_rel (fun (f : V 33 → ℝ) (a : ℝ) => f w = a) rfl rfl
      (fun {_ _ _ _} h1 h2 => congrArg₂ (· + ·) h1 h2) (fun {_ _ _ _} h1 h2 => congrArg₂ (· * ·) h1 h2)
      params (par d w) (fun _=>rfl) i
  rwa [eq] at h

theorem system_center (d : Box) (i : Fin 33) : (chart (cp d) i).Mem (chart (par d 0) i) := by
  apply chart_rel I.Mem I.mem_zero I.mem_one (fun {_ _ _ _} h1 h2=>h1.add h2) (fun {_ _ _ _} h1 h2=>h1.mul h2)
  intro k
  cases h : d.slot k <;> simpa [par,h,cp,scaled] using I.mem_point (d.center k)

def targetRaw (κ : ℤ) (i : Fin 33) : ℤ := if i=32 then scale else if i=3 then κ else 0
noncomputable def targetPoly (κ : ℤ) : ℝ[X] := X^32 + C (scaled κ)*X^3
theorem target_coeff (κ : ℤ) (i : Fin 33) :
    (targetPoly κ).coeff i.val = scaled (targetRaw κ i) := by
  simp only [targetPoly,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,targetRaw]
  by_cases h : i=32
  · subst i
    norm_num [scaled,scale]
  by_cases g : i=3
  · subst i
    norm_num [h,scaled,scale]
  have h' : i.val≠32 := fun e=>h (Fin.ext e)
  have g' : i.val≠3 := fun e=>g (Fin.ext e)
  simp [h,g,h',g',scaled]

/-- A dyadic certificate in the raw product20 chart covers every target in
its full 33-coefficient cube. All integer numerators share denominator 2^80. -/
theorem covers_raw_of_bounds (d : Box) (target : Fin 33 → ℤ) (eta eb rb lb : ℤ)
    (rnum : Fin 33 → Fin 33 → ℤ) (fc : Fin 33 → I) (ji : RI 33)
    (hrad : 0 ≤ d.radius) (heta : 0 ≤ eta) (he : 0 ≤ eb) (hrb : 0 ≤ rb)
    (hl : 0 ≤ lb) (hL : lb < scale) (room : eb*scale+rb*eta+lb*d.radius ≤ d.radius*scale)
    (hcenter : ∀ i, chart (cp d) i = fc i)
    (hjac : ∀ i, (chart (inputJet d) i).slope = ji i)
    (boundJ : ∀ i, rowBound (errI (fun k j=>I.point (rnum k j)) ji i) ≤ lb)
    (boundC : ∀ i, (dotI (fun j=>I.point (rnum i j)) (fun j=>fc j + -(I.point (target j)))).bound ≤ eb)
    (boundR : ∀ i, rowBound (fun j=>I.point (rnum i j)) ≤ rb)
    (p : ℝ[X]) (hd : p.natDegree ≤ 32)
    (near : ∀ i : Fin 33, |scaled (target i) - p.coeff i.val| ≤ scaled eta) :
    Computes (inputs ℝ) 6 p := by
  let base (i : Fin 33) := scaled (target i)
  let R (i j : Fin 33) := scaled (rnum i j)
  have hh := roots_of_raw (fun w=>chart (par d w)) base (fun i => (chart (inputJet d) i).val)
    (fun j=>fc j + -(I.point (target j))) (fun k j=>I.point (rnum k j)) ji R
    d.radius eta eb rb lb hrad heta he hrb hl hL room (fun i j=>I.mem_point _)
  have hf (i) : Covers {x : V 33 | ‖x‖ ≤ scaled d.radius}
      (⟨(chart (inputJet d) i).val,ji i⟩ : Jet 33) (fun x => chart (par d x) i) := by
    rw [← hjac]
    have eq : {x : V 33 | ‖x‖ ≤ scaled d.radius} = domain d := by
      ext x
      change ‖x‖ ≤ scaled d.radius ↔ ∀ j, |x j| ≤ scaled d.radius
      have hn : 0 ≤ scaled d.radius := div_nonneg (by exact_mod_cast hrad) I.scale_pos.le
      simpa only [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg (x := x) hn)
    have pack (z : Jet 33) : (⟨z.val,z.slope⟩ : Jet 33) = z := rfl
    rw [eq,pack]
    exact system_cover d i
  have hc (i : Fin 33) : (fc i + -(I.point (target i))).Mem (chart (par d 0) i - base i) := by
    rw [←hcenter]
    exact (system_center d i).add (I.mem_point _).neg
  obtain ⟨w,_,hw⟩ := hh hf hc boundJ boundC boundR (fun i=>p.coeff i.val)
    near
  have eq : Rank32.wire .product20 (fun j=>C (par d w j)) X = p := by
    ext i
    by_cases lt : i < 33
    · exact (chart_actual (par d w) ⟨i,lt⟩).symm.trans (congrFun hw ⟨i,lt⟩)
    · have hh := Rank32.wire_degree .product20 (par d w)
      rw [coeff_eq_zero_of_natDegree_lt (hh.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))]
  exact eq ▸ Rank32.wire_computes .product20 (par d w)

theorem covers_of_bounds (d : Box) (κ eta eb rb lb : ℤ)
    (rnum : Fin 33 → Fin 33 → ℤ) (fc : Fin 33 → I) (ji : RI 33)
    (hrad : 0 ≤ d.radius) (heta : 0 ≤ eta) (he : 0 ≤ eb) (hrb : 0 ≤ rb)
    (hl : 0 ≤ lb) (hL : lb < scale) (room : eb*scale+rb*eta+lb*d.radius ≤ d.radius*scale)
    (hcenter : ∀ i, chart (cp d) i = fc i)
    (hjac : ∀ i, (chart (inputJet d) i).slope = ji i)
    (boundJ : ∀ i, rowBound (errI (fun k j=>I.point (rnum k j)) ji i) ≤ lb)
    (boundC : ∀ i, (dotI (fun j=>I.point (rnum i j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb)
    (boundR : ∀ i, rowBound (fun j=>I.point (rnum i j)) ≤ rb)
    (p : ℝ[X]) (hd : p.natDegree ≤ 32)
    (near : ∀ i : Fin 33, |(targetPoly κ).coeff i.val - p.coeff i.val| ≤ scaled eta) :
    Computes (inputs ℝ) 6 p := by
  apply covers_raw_of_bounds d (targetRaw κ) eta eb rb lb rnum fc ji
    hrad heta he hrb hl hL room hcenter hjac boundJ boundC boundR p hd
  simpa only [target_coeff] using near

end MultiplicationBudget.Cubic32
