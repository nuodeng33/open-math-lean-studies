import MatrixCertificates.MultiplicationCubicTail
import MatrixCertificates.MultiplicationDegree31Border
import Mathlib.Analysis.Calculus.TangentCone

/-! Ordinary (unweighted) rays through X^32. The lower three coefficients
can be restored in the certified raw product20 readout after normalization. -/
namespace MultiplicationBudget.MonomialRays
open Polynomial Filter Topology
noncomputable section

open MatrixCertificates.Dyadic Cubic32 Cubic32.Cert
open private MultiplicationBudget.CubicTail.small_odd_root from MatrixCertificates.MultiplicationCubicTail
open private MultiplicationBudget.Cubic32.Cert.center_eq
  MultiplicationBudget.Cubic32.Cert.jac_eq MultiplicationBudget.Cubic32.Cert.slope_bound
  MultiplicationBudget.Cubic32.Cert.residual_bound MultiplicationBudget.Cubic32.Cert.row_bound
  from MatrixCertificates.Degree32CubicResult

set_option maxHeartbeats 1500000 in
/-- Retain the actual raw weights from the certified contraction at the cubic
anchor; the accessible formula is stronger than a generic Computes witness. -/
private theorem raw_cube (y : Fin 33→ℝ)
    (near : ∀ i : Fin 33, |(CubicTail.anchor certifiedCubic).coeff i-y i| ≤ certifiedRadius) :
    ∃ z : Fin 35→ℝ, ∀ i : Fin 33, (Rank32.wire .product20 (fun j=>C (z j)) X).coeff i=y i := by
  let d := Cubic32.Cert.box
  let tgt := targetRaw Cubic32.Cert.κ
  let base (i : Fin 33) := scaled (tgt i)
  let R (i j : Fin 33) := scaled (r i j)
  have hr : 0≤d.radius := by decide +kernel
  have hh := roots_of_raw (fun w=>chart (par d w)) base (fun i => (chart (inputJet d) i).val)
    (fun j=>fc j + -(I.point (tgt j))) (fun k j=>I.point (r k j)) ji R
    d.radius Cubic32.Cert.eta eb rb lb hr (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ _=>I.mem_point _)
  have hf (i) : Covers {x : V 33 | ‖x‖ ≤ scaled d.radius}
      (⟨(chart (inputJet d) i).val,ji i⟩ : Jet 33) (fun x => chart (par d x) i) := by
    rw [← MultiplicationBudget.Cubic32.Cert.jac_eq]
    have e : {x : V 33 | ‖x‖ ≤ scaled d.radius} = domain d := by
      ext x
      change ‖x‖≤scaled d.radius ↔ ∀j, |x j|≤scaled d.radius
      have n : 0≤scaled d.radius := div_nonneg (by exact_mod_cast hr) I.scale_pos.le
      simpa only [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg (x:=x) n)
    have pack (z : Jet 33) : (⟨z.val,z.slope⟩ : Jet 33) = z := rfl
    rw [e,pack]
    exact system_cover d i
  have hc (i : Fin 33) : (fc i + -(I.point (tgt i))).Mem (chart (par d 0) i - base i) := by
    rw [← MultiplicationBudget.Cubic32.Cert.center_eq]
    exact (system_center d i).add (I.mem_point _).neg
  have hk : scaled Cubic32.Cert.κ=certifiedCubic := by norm_num [scaled,Cubic32.Cert.κ,certifiedCubic,scale]
  have hε : scaled Cubic32.Cert.eta=certifiedRadius := by norm_num [scaled,Cubic32.Cert.eta,certifiedRadius,scale]
  have ht (i : Fin 33) : base i=(CubicTail.anchor certifiedCubic).coeff i := by
    change scaled (targetRaw Cubic32.Cert.κ i)=_
    rw [← target_coeff]; simp only [targetPoly,CubicTail.anchor,hk]
  obtain ⟨w,_,ew⟩ := hh hf hc MultiplicationBudget.Cubic32.Cert.slope_bound MultiplicationBudget.Cubic32.Cert.residual_bound
    MultiplicationBudget.Cubic32.Cert.row_bound y (by change ∀ i, |base i-y i| ≤ scaled Cubic32.Cert.eta; simpa only [ht,hε] using near)
  exact ⟨par d w,fun i=>(chart_actual (par d w) i).symm.trans (congrFun ew i)⟩

private def addLow (w : Fin 35→ℝ) (a b c : ℝ) (i : Fin 35) : ℝ :=
  if i=27 then w i+a else if i=28 then w i+b else if i=29 then w i+c else w i

private theorem readout_add (a b c r₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇ : ℝ) (u v w y z : ℝ[X]) :
    C (r₀+a)+C (r₁+b)*X+C (r₂+c)*(X*X)+C r₃*u+C r₄*v+C r₅*w+C r₆*y+C r₇*z =
    (C r₀+C r₁*X+C r₂*(X*X)+C r₃*u+C r₄*v+C r₅*w+C r₆*y+C r₇*z)+C a+C b*X+C c*X^2 := by
  simp only [map_add,add_mul,sq]; abel

/-- The three weights 27,28,29 multiply 1,X,X² directly in the final
product20 readout. All six gate registers use earlier indices. -/
theorem wire_add_low (w : Fin 35→ℝ) (a b c : ℝ) :
    Rank32.wire .product20 (fun j=>C (addLow w a b c j)) X =
    Rank32.wire .product20 (fun j=>C (w j)) X + C a+C b*X+C c*X^2 := by
  exact readout_add a b c (w 27) (w 28) (w 29) (w 30) (w 31) (w 32) (w 33) (w 34) _ _ _ _ _

theorem high_cube_has_raw_weights (p : ℝ[X]) (hd : p.natDegree≤32)
    (near : ∀ i : Fin 33, 3 ≤ i.val → |(CubicTail.anchor certifiedCubic).coeff i-p.coeff i| ≤ certifiedRadius) :
    ∃ z : Fin 35→ℝ, Rank32.wire .product20 (fun j=>C (z j)) X=p := by
  let y (i : Fin 33) := if i.val<3 then 0 else p.coeff i
  have epsilon : 0≤certifiedRadius := by norm_num [certifiedRadius]
  obtain ⟨w,hw⟩ := raw_cube y (by
    intro i
    by_cases low : i.val<3
    · simp only [CubicTail.anchor,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,
        if_neg (by omega : i.val≠32),if_neg (by omega : i.val≠3),y,if_pos low,add_zero,sub_zero,abs_zero]
      exact epsilon
    · simpa only [y,if_neg low] using near i (le_of_not_gt low))
  refine ⟨addLow w (p.coeff 0) (p.coeff 1) (p.coeff 2),?_⟩
  ext i
  rw [wire_add_low]
  by_cases h : i<33
  · have e := hw ⟨i,h⟩
    change (Rank32.wire .product20 (fun j=>C (w j)) X).coeff i = if i<3 then 0 else p.coeff i at e
    simp only [coeff_add,coeff_C,coeff_C_mul_X,coeff_C_mul_X_pow,e]
    by_cases lo : i<3
    · interval_cases i <;> simp
    · simp [lo,show i≠0 by omega,show i≠1 by omega,show i≠2 by omega]
  · have size := Rank32.wire_degree .product20 w
    simp only [coeff_add,coeff_C,coeff_C_mul_X,coeff_C_mul_X_pow,if_neg (by omega : i≠0),
      if_neg (by omega : i≠1),if_neg (by omega : i≠2),add_zero,
      coeff_eq_zero_of_natDegree_lt (size.trans_lt (by omega : 32 < i)),coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega : 32 < i))]

/-- Ordinary affine line in the ambient 33-dimensional coefficient space.
Allowing a degree-32 direction also permits the leading coefficient to vary. -/
def ray (q : ℝ[X]) (t : ℝ) := (X:ℝ[X])^32 + C t*q

theorem exact_ray (q : ℝ[X]) (hq : q.natDegree≤32) (cubic : q.coeff 3≠0) :
    ∃ δ : ℝ, 0<δ ∧ ∀ t : ℝ, t≠0 → |t| < δ →
      (ray q t).natDegree=32 ∧ Computes (inputs ℝ) 6 (ray q t) := by
  let k := certifiedCubic
  let ε := certifiedRadius
  have hk : k≠0 := by norm_num [k,certifiedCubic]
  have he : 0<ε := by norm_num [ε,certifiedRadius]
  have he1 : ε<1 := by norm_num [ε,certifiedRadius]
  let W := 1+∑ j : Fin 33, |k*q.coeff j/q.coeff 3|
  have pw : 0<W := by dsimp [W]; positivity
  let d := min 1 (ε/W)
  have pd : 0<d := lt_min (by norm_num) (div_pos he pw)
  let δ := |k/q.coeff 3| * d^29
  have pos : 0<δ := mul_pos (abs_pos.mpr (div_ne_zero hk cubic)) (pow_pos pd _)
  refine ⟨δ,pos,?_⟩
  intro t nt small
  have ratio : |t*q.coeff 3/k| < d^29 := by
    rw [abs_div,abs_mul,div_lt_iff₀ (abs_pos.mpr hk)]
    have h : |t| < |k| / |q.coeff 3| * d^29 := by simpa only [δ,abs_div] using small
    calc |t| * |q.coeff 3| < (|k| / |q.coeff 3| * d^29)* |q.coeff 3| :=
          mul_lt_mul_of_pos_right h (abs_pos.mpr cubic)
         _ = _ := by field_simp
  obtain ⟨r,hr,pow⟩ := MultiplicationBudget.CubicTail.small_odd_root d (t*q.coeff 3/k) pd ratio
  have nr : r≠0 := by intro z; subst r; exact (div_ne_zero (mul_ne_zero nt cubic) hk) (by simpa using pow.symm)
  have tform : t=k*r^29/q.coeff 3 := by rw [pow]; field_simp
  let p := ray q t
  let Q := (r⁻¹^32) • p.comp (C r*X)
  have coeffQ (i : ℕ) : Q.coeff i=r⁻¹^32*(p.coeff i * r^i) := by
    simp only [Q,coeff_smul,smul_eq_mul,comp_C_mul_X_coeff]
  have cap : p.natDegree≤32 := (natDegree_add_le ..).trans (max_le (by simp) ((natDegree_C_mul_le t q).trans hq))
  have capQ : Q.natDegree≤32 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeffQ,coeff_eq_zero_of_natDegree_lt (cap.trans_lt hi),zero_mul,mul_zero]
  have high (i : ℕ) (hi : 3 ≤ i) : Q.coeff i=(if i=32 then 1 else 0)+k*q.coeff i/q.coeff 3*r^(i-3) := by
    rw [coeffQ]
    simp only [p,ray,coeff_add,coeff_X_pow,coeff_C_mul]
    have hyp : r^(i-3)*r^3=r^i := by rw [←pow_add,Nat.sub_add_cancel hi]
    rw [tform,inv_pow]
    by_cases top : i=32
    · subst i; simp only [if_true,Nat.reduceSubDiff]
      field_simp
    · simp only [if_neg top,zero_add]
      rw [← hyp]; field_simp
  have shrink (i : Fin 33) (hi : 3 < i.val) : |k*q.coeff i/q.coeff 3*r^(i.val-3)| ≤ ε := by
    have coeff : |k*q.coeff i/q.coeff 3| ≤ W := by
      have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun j : Fin 33=>|k*q.coeff j/q.coeff 3|)
        (fun _ _=>abs_nonneg _) (Finset.mem_univ i)
      dsimp only [W]; linarith
    have one : |r| ≤ 1 := hr.le.trans (min_le_left ..)
    have power : |r| ^ (i.val-3) ≤ |r| := by
      simpa only [pow_one] using pow_le_pow_of_le_one (abs_nonneg r) one (m:=1) (n:=i.val-3) (by omega)
    rw [abs_mul,abs_pow]
    calc _ ≤ W* |r| := mul_le_mul coeff power (pow_nonneg (abs_nonneg _) _) pw.le
         _ ≤ ε := (le_div_iff₀' pw).mp (hr.le.trans (min_le_right ..))
  have near (i : Fin 33) (hi : 3 ≤ i.val) :
      |(CubicTail.anchor certifiedCubic).coeff i-Q.coeff i| ≤ certifiedRadius := by
    rw [high i hi]; simp only [CubicTail.anchor,coeff_add,coeff_X_pow,coeff_C_mul_X_pow]
    by_cases e : i.val=3
    · rw [e]
      norm_num [k,cubic,certifiedRadius]
    · simp only [if_neg e,add_zero,sub_add_cancel_left,abs_neg]; exact shrink i (by omega)
  obtain ⟨z,raw⟩ := high_cube_has_raw_weights Q capQ near
  have prog : Computes (inputs ℝ) 6 Q := raw ▸ Rank32.wire_computes .product20 z
  have scaled := (prog.rescaleInput r⁻¹).scaleOutput (r^32)
  have back : r^32 • Q.comp (C r⁻¹*X)=p := by
    ext i; simp only [coeff_smul,smul_eq_mul,comp_C_mul_X_coeff,coeffQ,inv_pow]; field_simp
  rw [back] at scaled
  refine ⟨Nat.le_antisymm cap (le_natDegree_of_ne_zero ?_),scaled⟩
  have nzQ : Q.coeff 32≠0 := by
    intro zero
    have h := near 32 (by decide)
    change |(CubicTail.anchor certifiedCubic).coeff 32-Q.coeff 32| ≤ ε at h
    norm_num [CubicTail.anchor,coeff_X_pow,zero] at h
    linarith
  intro z0
  apply nzQ; rw [coeffQ,z0,zero_mul,mul_zero]

/-- When the direction also has degree 31, the degree-31 boundary cube
gives exact outputs for both unbounded ends of the same ordinary line. -/
theorem exact_ray_near_and_far (q : ℝ[X]) (degree : q.natDegree=31) (cubic : q.coeff 3≠0) :
    ∃ δ R : ℝ, 0<δ ∧ δ<R ∧ ∀ t : ℝ, t≠0 → (|t| < δ ∨ R < |t|) →
      (ray q t).natDegree=32 ∧ Computes (inputs ℝ) 6 (ray q t) := by
  obtain ⟨δ,pos,small⟩ := exact_ray q (degree.le.trans (by decide)) cubic
  obtain ⟨r,hr,ends⟩ := degree31_ambient_border q degree
  let R := max δ (1/r)+1
  refine ⟨δ,R,pos,by dsimp only [R]; linarith [le_max_left δ (1/r)],?_⟩
  intro t nt orCase
  rcases orCase with h|big
  · exact small t nt h
  · have lead : 1/r < |t| := by dsimp only [R] at big; linarith [le_max_right δ (1/r)]
    have invSmall : |t⁻¹| < r := by
      rw [abs_inv]
      rw [inv_lt_comm₀ (abs_pos.mpr nt) hr]
      simpa only [one_div] using lead
    obtain ⟨deg,prog⟩ := ends t⁻¹ (inv_ne_zero nt) invSmall
    have eq : t • (C t⁻¹*X^32+q)=ray q t := by
      simp only [smul_eq_C_mul,ray,mul_add,←mul_assoc,←map_mul,mul_inv_cancel₀ nt,map_one,one_mul]
    rw [← eq,smul_eq_C_mul,natDegree_C_mul (by exact nt),deg]
    exact ⟨rfl,by simpa only [smul_eq_C_mul] using prog.scaleOutput t⟩

abbrev Ambient := Fin 33→ℝ
def monomialVector : Ambient := fun i=>(X^32:ℝ[X]).coeff i
def outputs : Set Ambient := Upper.coefficientOutputs 32

theorem exact_direction (v : Ambient) (cubic : v 3≠0) :
    ∃ δ : ℝ, 0<δ ∧ ∀ t : ℝ, t≠0 → |t| < δ → monomialVector+t • v ∈ outputs := by
  let q := Degree30.readPoly (List.ofFn v)
  have co (i : Fin 33) : q.coeff i=v i := by
    change (Degree30.readPoly (List.ofFn v)).coeff i=_
    rw [Degree30.read_coeff,List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt)]
    simp only [Option.getD_some,List.getElem_ofFn]
  have degree : q.natDegree≤32 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    change (Degree30.readPoly (List.ofFn v)).coeff i=0
    rw [Degree30.read_coeff,List.getElem?_eq_none (by rw [List.length_ofFn]; omega)]; rfl
  obtain ⟨δ,pos,cover⟩ := exact_ray q degree ((co 3) ▸ cubic)
  refine ⟨δ,pos,?_⟩
  intro t nt tiny
  obtain ⟨deg,prog⟩ := cover t nt tiny
  exact ⟨ray q t,6,le_rfl,prog,deg,fun i => by simp [monomialVector,ray,coeff_add,coeff_C_mul,co i,smul_eq_mul]⟩

private theorem dense_cubic_directions : Dense {v : Ambient | v 3≠0} := by
  intro v
  by_cases good : v 3≠0
  · exact subset_closure good
  · apply Metric.mem_closure_iff.mpr
    intro r hr
    have zero : v 3=0 := not_not.mp good
    refine ⟨Function.update v 3 (r/2),by simp [ne_of_gt (by linarith : 0<r/2)],(dist_pi_lt_iff hr).mpr ?_⟩
    intro i
    by_cases eq : i=3
    · subst i; simp [Real.dist_eq,zero,abs_of_pos (by linarith : 0<r/2)]; linarith
    · simp [Function.update_of_ne eq,hr]

/-- Every nonempty open set of ordinary directions contains a direction
whose full punctured real ray germ consists of exact outputs. -/
theorem no_omitted_open_cone (U : Set Ambient) (hu : IsOpen U) (ne : U.Nonempty) :
    ∃ v ∈ U, v 3≠0 ∧ ∃ δ : ℝ, 0<δ ∧
      ∀ t : ℝ, t≠0 → |t| < δ → monomialVector+t • v ∈ outputs := by
  obtain ⟨v,hv,inside⟩ := dense_cubic_directions.exists_mem_open hu ne
  exact ⟨v,inside,hv,exact_direction v hv⟩

/-- In the full coefficient space, including variations of the leading
coefficient, the ordinary tangent cone at X^32 is the entire space. -/
theorem tangentConeAt_monomial : tangentConeAt ℝ outputs monomialVector = Set.univ := by
  apply Set.eq_univ_of_forall
  intro v
  obtain ⟨w,nonzero,lim⟩ := mem_closure_iff_seq_limit.mp (dense_cubic_directions v)
  choose δ pos cover using fun n=>exact_direction (w n) (nonzero n)
  let c (n : ℕ) := max ((n:ℝ)+1) (2/δ n)
  have cp (n : ℕ) : 0<c n := (by positivity : (0:ℝ)<n+1).trans_le (le_max_left ..)
  have tiny (n : ℕ) : |(c n)⁻¹| < δ n := by
    rw [abs_of_pos (inv_pos.mpr (cp n)),inv_lt_comm₀ (cp n) (pos n)]
    calc (δ n)⁻¹ = 1/δ n := (one_div _).symm
         _ < 2/δ n := (div_lt_div_iff_of_pos_right (pos n)).mpr (by norm_num)
         _ ≤ _ := le_max_right ..
  refine ⟨c,fun n=>(c n)⁻¹ • w n,Eventually.of_forall (fun n =>
    cover n _ (inv_ne_zero (cp n).ne') (tiny n)),?_,?_⟩
  · apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R:=ℝ))
    intro n
    rw [Real.norm_eq_abs,abs_of_pos (cp n)]
    exact (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)).trans (le_max_left ..)
  · simpa only [smul_inv_smul₀ (cp _).ne'] using lim

#print axioms wire_add_low
#print axioms exact_ray_near_and_far
#print axioms no_omitted_open_cone
#print axioms tangentConeAt_monomial
#print axioms high_cube_has_raw_weights
#print axioms exact_ray
end
end MultiplicationBudget.MonomialRays
