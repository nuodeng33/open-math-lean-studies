module
public import StructureCompetition.Physical45.FiveReduction
public import Mathlib.Tactic.ComputeDegree
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction
open Polynomial
noncomputable section
lemma Red.of_nat (n : ℕ) : Red (n:ℝ) (n:E) := by simpa using Red.of_int (n:ℤ)
theorem zero2917 : (2917:E)=0 := CharP.cast_eq_zero E 2917
theorem good_den (n : ℕ) (hn : (n:ZMod 2917)≠0) : (n:E)≠0 := by
 let f : ZMod 2917 →+* E := ZMod.castHom (by rfl : 2917 ∣ 2917) E
 have h := f.injective.ne hn
 simpa using h
def markNum {R : Type*} [Ring R] (x : R) : R := (-271227111638996584305600)*x^0+(-1231354741146825635980191)*x^1+(7402068733806962289114560)*x^2+(16076826596218689012596400)*x^3+(-58221327088054914856704000)*x^4+(35449801616994798711040000)*x^5
theorem mark_num_real {x : ℝ} (h : marks5 x=0) : markNum x=0 := by
 unfold markNum; unfold marks5 at h
 linear_combination 35449801616994798711040000*h
theorem mark_scaled_integral {x : ℝ} (h : marks5 x=0) : IsIntegral ℤ (35449801616994798711040000*x) := by
 refine ⟨X^5+(C (-428339707375781023840436855064341540924524391526514157074124266497483739095036736249834591300918623061671936000000000000000000:ℤ)*X^0+C (-54856060361070217615617583685219054654021570774291648994258010970522852190342411687297024000000000000:ℤ)*X^1+C (9302094170513374040853032211888109720744158830885038907278054916096000000000:ℤ)*X^2+C (569920313466778267623673247443471909043744256000000:ℤ)*X^3+C (-58221327088054914856704000:ℤ)*X^4),Polynomial.monic_X_pow_add (by compute_degree!),?_⟩
 simp [Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_pow]
 have hx := mark_num_real h; unfold markNum at hx
 linear_combination 1579265821869243587361788744315505100371417420332228276288475782892553665205729031618560000000000000000*hx
theorem mark_red {x : ℝ} (h : marks5 x=0) : ∃ u : E,Red x u := by
 let a : O := ⟨35449801616994798711040000*x,mark_scaled_integral h⟩
 have d : (35449801616994798711040000:E)≠0 := good_den 35449801616994798711040000 (by decide)
 have harg:= (Red.of_intg a).div (Red.of_nat 35449801616994798711040000) d
 refine ⟨rho a/(35449801616994798711040000:E),?_⟩
 convert harg using 1
 dsimp [a]
 ring
theorem mark_transfer {x : ℝ} {u : E} (hx : Red x u) : Red (markNum x) (markNum u) := by
 unfold markNum
 repeat' first | apply Red.add | apply Red.mul | apply Red.pow | exact hx | exact Red.of_nat _ | exact Red.neg (Red.of_nat _)
theorem mark_split (u : E) : markNum u=35449801616994798711040000*((u-1008)*(u-1085)*(u-1549)*(u-2022)*(u-2399)) := by
 unfold markNum
 linear_combination ((99868946199138373994474837463924283200)*u^0+(-346615197737700746218884337203334323)*u^1+(468235576194353210709553867903680)*u^2+(-307318262222834975537179350800)*u^3+(97968299318046282856448000)*u^4+(0)*u^5) * zero2917
theorem mark_classes {x : ℝ} {u : E} (h : marks5 x=0) (hr : Red x u) :
 u=1008 ∨ u=1085 ∨ u=1549 ∨ u=2022 ∨ u=2399 := by
 have hh := mark_transfer hr
 rw [mark_num_real h] at hh
 have hz := hh.zero_right
 rw [mark_split] at hz
 have hd : (35449801616994798711040000:E)≠0 := good_den 35449801616994798711040000 (by decide)
 simpa only [mul_eq_zero,sub_eq_zero,hd,false_or,or_assoc] using hz
def scaleNum {R : Type*} [Ring R] (x : R) : R := (-717646291492537771158176896608)*x^0+(0)*x^1+(0)*x^2+(58746472877485192102129224657941)*x^3
theorem scale_num_real {x : ℝ} (h : x^3=alpha5) : scaleNum x=0 := by
 unfold scaleNum; unfold alpha5 at h
 linear_combination 58746472877485192102129224657941*h
theorem scale_scaled_integral {x : ℝ} (h : x^3=alpha5) : IsIntegral ℤ (58746472877485192102129224657941*x) := by
 refine ⟨X^3+(C (-2476703617806551972162241333279807490076480194317697887117001245709309185393849204193001540448:ℤ)*X^0+C (0:ℤ)*X^1+C (0:ℤ)*X^2),Polynomial.monic_X_pow_add (by compute_degree!),?_⟩
 simp [Polynomial.eval₂_add,Polynomial.eval₂_pow]
 have hx := scale_num_real h; unfold scaleNum at hx
 linear_combination 3451148075545103306464973632009509694303363948576183968454359481*hx
theorem scale_red {x : ℝ} (h : x^3=alpha5) : ∃ u : E,Red x u := by
 let a : O := ⟨58746472877485192102129224657941*x,scale_scaled_integral h⟩
 have d : (58746472877485192102129224657941:E)≠0 := good_den 58746472877485192102129224657941 (by decide)
 have harg:= (Red.of_intg a).div (Red.of_nat 58746472877485192102129224657941) d
 refine ⟨rho a/(58746472877485192102129224657941:E),?_⟩
 convert harg using 1
 dsimp [a]
 ring
theorem scale_transfer {x : ℝ} {u : E} (hx : Red x u) : Red (scaleNum x) (scaleNum u) := by
 unfold scaleNum
 repeat' first | apply Red.add | apply Red.mul | apply Red.pow | exact hx | exact Red.of_nat _ | exact Red.neg (Red.of_nat _) | exact (by simpa using Red.of_int 0 : Red 0 0)
theorem scale_split (u : E) : scaleNum u=58746472877485192102129224657941*((u-151)*(u-473)*(u-2293)) := by
 unfold scaleNum
 linear_combination ((3298279917144974476535054339686009723)*u^0+(-30254433531904873932596550698839615)*u^1+(58746472877485192102129224657941)*u^2+(0)*u^3) * zero2917
theorem scale_classes {x : ℝ} {u : E} (h : x^3=alpha5) (hr : Red x u) :
 u=151 ∨ u=473 ∨ u=2293 := by
 have hh := scale_transfer hr
 rw [scale_num_real h] at hh
 have hz := hh.zero_right
 rw [scale_split] at hz
 have hd : (58746472877485192102129224657941:E)≠0 := good_den 58746472877485192102129224657941 (by decide)
 simpa only [mul_eq_zero,sub_eq_zero,hd,false_or,or_assoc] using hz
#print axioms mark_classes
#print axioms scale_classes
end
end StructureCompetition.Physical45.Radial.FiveReduction
