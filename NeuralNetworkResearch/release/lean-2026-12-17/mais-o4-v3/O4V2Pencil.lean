import O4V2Dimension

/-! The exact first chamber for the normalized equilateral face of the 3 × 2 example.
 The global comparison with other admissible Gram matrices is separate. -/
open Set
namespace MAIS.O4.V2.Pencil
noncomputable section

def H (b : ℝ) : ℝ := -b^5/960 + 43*b^3/192 + 41*b^2/64 + 307*b/1536 + 1/16

def C (b : ℝ) : ℝ := b^5/1920 + b^4/128 - 7*b^3/384 + b^2/64 + 365*b/3072 + 211/3072

def N (b : ℝ) : ℝ := -64*b^9 - 576*b^8 + 19712*b^7 + 269760*b^6 + 450384*b^5 -
  745520*b^4 - 493120*b^3 - 1029000*b^2 - 1423805*b + 26515

def E (y : ℝ) : ℝ := 750484034691191292601121627925811036160000*y^9 -
  13426235790964480200219682519235161376161792000*y^8 +
  1604703869202207126892126656158098739876908236800*y^7 -
  367776041123678246585572054264811905433327999385600*y^6 +
  1657291849502675333942387100250615616037734993362944*y^5 -
  1168487355440531457608406443492005939866926674083840*y^4 +
  346126127339173326114167316412838882868507747287040*y^3 -
  49878414103029156596419155980438739400438485811200*y^2 +
  3183461781477679148432986163558776893183022118400*y -
  50760737903207302575039040149396269923526990451

theorem dH (b : ℝ) : deriv H b = -b^4/192 + 43*b^2/64 + 41*b/32 + 307/1536 := by
  have h := ((((((((hasDerivAt_id' b).fun_pow 5).neg).div_const 960).add
    ((((hasDerivAt_id' b).fun_pow 3).const_mul 43).div_const 192)).add
    ((((hasDerivAt_id' b).fun_pow 2).const_mul 41).div_const 64)).add
    (((hasDerivAt_id' b).const_mul 307).div_const 1536)).add
    ((hasDerivAt_const b (1:ℝ)).div_const 16)).deriv
  unfold H
  refine h.trans ?_
  norm_num <;> ring

theorem dC (b : ℝ) : deriv C b = b^4/384 + b^3/32 - 7*b^2/128 + b/32 + 365/3072 := by
  have h := ((((((((hasDerivAt_id' b).fun_pow 5).div_const 1920).add
    (((hasDerivAt_id' b).fun_pow 4).div_const 128)).sub
    ((((hasDerivAt_id' b).fun_pow 3).const_mul 7).div_const 384)).add
    (((hasDerivAt_id' b).fun_pow 2).div_const 64)).add
    (((hasDerivAt_id' b).const_mul 365).div_const 3072)).add
    ((hasDerivAt_const b (211:ℝ)).div_const 3072)).deriv
  unfold C
  refine h.trans ?_
  norm_num <;> ring

theorem dN (b : ℝ) : deriv N b = -576*b^8 - 4608*b^7 + 137984*b^6 + 1618560*b^5 + 2251920*b^4 - 2982080*b^3 - 1479360*b^2 - 2058000*b - 1423805 := by
  have h := ((((((((((((hasDerivAt_id' b).fun_pow 9).const_mul (-64)).sub
    (((hasDerivAt_id' b).fun_pow 8).const_mul 576)).add
    (((hasDerivAt_id' b).fun_pow 7).const_mul 19712)).add
    (((hasDerivAt_id' b).fun_pow 6).const_mul 269760)).add
    (((hasDerivAt_id' b).fun_pow 5).const_mul 450384)).sub
    (((hasDerivAt_id' b).fun_pow 4).const_mul 745520)).sub
    (((hasDerivAt_id' b).fun_pow 3).const_mul 493120)).sub
    (((hasDerivAt_id' b).fun_pow 2).const_mul 1029000)).sub
    ((hasDerivAt_id' b).const_mul 1423805)).add
    (hasDerivAt_const b (26515:ℝ))).deriv
  unfold N
  refine h.trans ?_
  norm_num <;> ring

theorem dE (y : ℝ) : deriv E y = 6754356312220721633410094651332299325440000*y^8 - 107409886327715841601757460153881291009294336000*y^7 + 11232927084415449888244886593106691179138357657600*y^6 - 2206656246742069479513432325588871432599967996313600*y^5 + 8286459247513376669711935501253078080188674966814720*y^4 - 4673949421762125830433625773968023759467706696335360*y^3 + 1038378382017519978342501949238516648605523241861120*y^2 - 99756828206058313192838311960877478800876971622400*y + 3183461781477679148432986163558776893183022118400 := by
  have h := ((((((((((((hasDerivAt_id' y).fun_pow 9).const_mul 750484034691191292601121627925811036160000).sub
    (((hasDerivAt_id' y).fun_pow 8).const_mul 13426235790964480200219682519235161376161792000)).add
    (((hasDerivAt_id' y).fun_pow 7).const_mul 1604703869202207126892126656158098739876908236800)).sub
    (((hasDerivAt_id' y).fun_pow 6).const_mul 367776041123678246585572054264811905433327999385600)).add
    (((hasDerivAt_id' y).fun_pow 5).const_mul 1657291849502675333942387100250615616037734993362944)).sub
    (((hasDerivAt_id' y).fun_pow 4).const_mul 1168487355440531457608406443492005939866926674083840)).add
    (((hasDerivAt_id' y).fun_pow 3).const_mul 346126127339173326114167316412838882868507747287040)).sub
    (((hasDerivAt_id' y).fun_pow 2).const_mul 49878414103029156596419155980438739400438485811200)).add
    ((hasDerivAt_id' y).const_mul 3183461781477679148432986163558776893183022118400)).sub
    (hasDerivAt_const y (50760737903207302575039040149396269923526990451:ℝ))).deriv
  unfold E
  refine h.trans ?_
  norm_num <;> ring

theorem stationary (b : ℝ) : 2 * deriv C b * H b - C b * deriv H b = N b / 23592960 := by
  rw [dC,dH]
  unfold C H N
  ring
theorem monoN : StrictAntiOn N (Icc 0 (1/2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · unfold N; fun_prop
  intro b hx
  obtain ⟨hlo,hhi⟩ := (interior_subset hx : b ∈ Icc (0:ℝ) (1/2))
  rw [dN]
  linarith only [pow_nonneg hlo 8, pow_nonneg hlo 7, pow_le_pow_left₀ hlo hhi 6, pow_le_pow_left₀ hlo hhi 5, pow_le_pow_left₀ hlo hhi 4, pow_nonneg hlo 3, pow_nonneg hlo 2, pow_nonneg hlo 1]
theorem monoE : StrictMonoOn E (Icc 0 (1/40)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · unfold E; fun_prop
  intro y hx
  obtain ⟨hlo,hhi⟩ := (interior_subset hx : y ∈ Icc (0:ℝ) (1/40))
  rw [dE]
  linarith only [pow_nonneg hlo 8, pow_le_pow_left₀ hlo hhi 7, pow_nonneg hlo 6, pow_le_pow_left₀ hlo hhi 5, pow_nonneg hlo 4, pow_le_pow_left₀ hlo hhi 3, pow_nonneg hlo 2, pow_le_pow_left₀ hlo hhi 1]

theorem center : ∃ b : ℝ, (18376372985439:ℝ)/1000000000000000 < b ∧
    b < (18376372985440:ℝ)/1000000000000000 ∧ N b = 0 := by
  have hn : 0 < N (18376372985439 / 1000000000000000) := by norm_num [N]
  have hp : N (18376372985440 / 1000000000000000) < 0 := by norm_num [N]
  obtain ⟨b,⟨l,u⟩,he⟩ := intermediate_value_Icc' (by norm_num : (18376372985439:ℝ) /
      1000000000000000 ≤ 18376372985440 / 1000000000000000)
      (show ContinuousOn N _ from by unfold N; fun_prop) (show (0:ℝ) ∈ Icc _ _ from ⟨hp.le,hn.le⟩)
  refine ⟨b,l.lt_of_ne ?_,u.lt_of_ne ?_,he⟩
  · rintro rfl; exact hn.ne he.symm
  · rintro rfl; exact hp.ne he

theorem narrow {b : ℝ} (hb : b ∈ Icc (0:ℝ) (1/2)) (hn : N b = 0) :
    (18376372985439:ℝ)/1000000000000000 < b ∧ b < (18376372985440:ℝ)/1000000000000000 := by
  obtain ⟨x,hx,hx',hNx⟩ := center
  have h : x ∈ Icc (0:ℝ) (1/2) := ⟨by linarith,by linarith⟩
  exact (monoN.injOn h hb (hNx.trans hn.symm)) ▸ ⟨hx,hx'⟩
#print axioms center
#print axioms narrow

theorem bracket {b : ℝ} (hb : b ∈ Icc (0:ℝ) (1/2)) (hn : N b = 0) :
    ((70873450697210:ℝ)/1000000000000000 < C b ∧ C b < 70873450697211/1000000000000000) ∧
    ((66390604970551:ℝ)/1000000000000000 < H b ∧ H b < 66390604970553/1000000000000000) := by
  have ⟨hl,hu⟩ := narrow hb hn
  have ll := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 18376372985439/1000000000000000) hl.le
  have uu := pow_le_pow_left₀ hb.1 hu.le
  unfold C H
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith only [ll 5,ll 4,uu 3,ll 2,hl]
  · linarith only [uu 5,uu 4,ll 3,uu 2,hu]
  · linarith only [uu 5,ll 3,ll 2,hl]
  · linarith only [ll 5,uu 3,uu 2,hu]

theorem envelope {b : ℝ} (hb : b ∈ Icc (0:ℝ) (1/2)) (hn : N b = 0) :
    (1985:ℝ)/86218 < 1/4 - 3 * C b ^ 2 / H b ∧
    1/4 - 3 * C b ^ 2 / H b < (3947:ℝ)/171437 := by
  obtain ⟨⟨cl,cu⟩,hl,hu⟩ := bracket hb hn
  have ch : 0 < C b := by linarith only [cl]
  have hh : 0 < H b := by linarith only [hl]
  rw [lt_sub_comm,div_lt_iff₀ hh,sub_lt_comm,lt_div_iff₀ hh]
  constructor
  · linarith only [pow_le_pow_left₀ ch.le cu.le 2,hl]
  · linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 70873450697210/1000000000000000) cl.le 2,hu]
#print axioms envelope

end
end MAIS.O4.V2.Pencil
