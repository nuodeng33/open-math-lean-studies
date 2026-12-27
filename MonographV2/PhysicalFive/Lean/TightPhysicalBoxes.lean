import FiniteRowCert
set_option autoImplicit false
namespace StructureCompetition.Physical45.CompensationRoots.RealBox
open Set
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
def yL : ℝ := (-1010408762937915015010092896055904431444747506284055900221867758548683122392085770821923702013713164476708949304047673548490601764855940828677434520564190916470014723244091635368343603828206718795909388059666103882703535769426472081/776259046150354467574489744231251277628443008558348305569526019013025476343188443165439204414323238975243865348565536603085790022057407195722143637520590569602227488010424952775132642815799222412631499596858234375446423426908028928:ℝ)
def yH : ℝ := (-2020817525875830030020185792111808862889495012568111800443735517097366244784171541643847404027426328953417898608095347096981203529711881657354869041128381832940029446488183270736687207656413437591818776119332207765407071538852944161/1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408828646477950487730697131073206171580044114814391444287275041181139204454976020849905550265285631598444825262999193716468750892846853816057856:ℝ)
def u0L : ℝ := (-9465514274950545710778353706134673629832774687170295194290805667622458800925789726925070134355511652638025/2293498615990071511610820895302086940796564989168281123737588839386922876088484808070018553110125686554624:ℝ)
def u0H : ℝ := (-1183189284368818213847294213266834203729096835896286899286350708452807350115723715865633766794438956579753/286687326998758938951352611912760867599570623646035140467198604923365359511060601008752319138765710819328:ℝ)
def u1L : ℝ := (1071335975256906990202222101120941328813154874739110907611261385819601271597032416235343075643266775751775/1146749307995035755805410447651043470398282494584140561868794419693461438044242404035009276555062843277312:ℝ)
def u1H : ℝ := (2142671950513813980404444202241882657626309749478221815222522771639202543194064832470686151286533551503551/2293498615990071511610820895302086940796564989168281123737588839386922876088484808070018553110125686554624:ℝ)
def u2L : ℝ := (772095296392188062985520345353624437207479157537651656429641471315631529454171695875767799985749411643875/573374653997517877902705223825521735199141247292070280934397209846730719022121202017504638277531421638656:ℝ)
def u2H : ℝ := (3088381185568752251942081381414497748829916630150606625718565885262526117816686783503071199942997646575501/2293498615990071511610820895302086940796564989168281123737588839386922876088484808070018553110125686554624:ℝ)

theorem tight_y {y:ℝ} (hp:Phi y=0):y∈Ioo yL yH := by
 obtain ⟨w,_,_,hw⟩:=phi_unique
 obtain ⟨v,hv,ev⟩:=intermediate_value_Ioo (f:=Phi) (show yL≤yH by norm_num [yL,yH])
   (show Continuous Phi by unfold Phi;fun_prop).continuousOn (show 0∈Ioo (Phi yL) (Phi yH) by constructor <;> norm_num [Phi,yL,yH])
 rw [hw _ hp,←hw _ ev];exact hv

theorem quadratic_bern (s a b y t:ℝ) (hy:y∈Ioo a b)
 (h0:0<s*finiteTest a t) (h1:0<s*(4*finiteTest ((a+b)/2) t-finiteTest a t-finiteTest b t)) (h2:0<s*finiteTest b t):
 0<s*finiteTest y t := by
 have e:(b-a)^2*(s*finiteTest y t)=(b-y)^2*(s*finiteTest a t)+(b-y)*(y-a)*(s*(4*finiteTest ((a+b)/2) t-finiteTest a t-finiteTest b t))+(y-a)^2*(s*finiteTest b t):=by
  unfold finiteTest pos0 pos1 pos2 pos3;ring
 have l:0<y-a:=sub_pos.mpr hy.1
 have h:0<b-y:=sub_pos.mpr hy.2
 have k:0<(b-a)^2*(s*finiteTest y t):=e▸add_pos (add_pos (mul_pos (sq_pos_of_pos h) h0) (mul_pos (mul_pos h l) h1)) (mul_pos (sq_pos_of_pos l) h2)
 exact pos_of_mul_pos_right k (sq_nonneg _)
theorem sign_u0L {y:ℝ} (hy:y∈Ioo yL yH) :0<(1:ℝ)*finiteTest y u0L:=by
 apply quadratic_bern _ _ _ _ _ hy <;> norm_num [finiteTest,pos0,pos1,pos2,pos3,yL,yH,u0L]
theorem sign_u0H {y:ℝ} (hy:y∈Ioo yL yH) :0<(-1:ℝ)*finiteTest y u0H:=by
 apply quadratic_bern _ _ _ _ _ hy <;> norm_num [finiteTest,pos0,pos1,pos2,pos3,yL,yH,u0H]
theorem sign_u1L {y:ℝ} (hy:y∈Ioo yL yH) :0<(-1:ℝ)*finiteTest y u1L:=by
 apply quadratic_bern _ _ _ _ _ hy <;> norm_num [finiteTest,pos0,pos1,pos2,pos3,yL,yH,u1L]
theorem sign_u1H {y:ℝ} (hy:y∈Ioo yL yH) :0<(1:ℝ)*finiteTest y u1H:=by
 apply quadratic_bern _ _ _ _ _ hy <;> norm_num [finiteTest,pos0,pos1,pos2,pos3,yL,yH,u1H]
theorem sign_u2L {y:ℝ} (hy:y∈Ioo yL yH) :0<(1:ℝ)*finiteTest y u2L:=by
 apply quadratic_bern _ _ _ _ _ hy <;> norm_num [finiteTest,pos0,pos1,pos2,pos3,yL,yH,u2L]
theorem sign_u2H {y:ℝ} (hy:y∈Ioo yL yH) :0<(-1:ℝ)*finiteTest y u2H:=by
 apply quadratic_bern _ _ _ _ _ hy <;> norm_num [finiteTest,pos0,pos1,pos2,pos3,yL,yH,u2H]

theorem tight_positions {y:ℝ} (hp:Phi y=0) :
 y∈Ioo yL yH ∧ ∃a∈Ioo u0L u0H,∃b∈Ioo u1L u1H,∃c∈Ioo u2L u2H,
 ∀u,finiteTest y u=0 ↔ u=a ∨ u=b ∨ u=c := by
 have hy:=tight_y hp
 have H:∀u∈Ioo yL yH,u∈Ioo lo hi:=by intro u hu;constructor;exact lt_trans (by norm_num [lo,yL]) hu.1;exact lt_trans hu.2 (by norm_num [hi,yH])
 obtain ⟨a,ha,b,hb,c,hc,_,all⟩:=three_finite_positions (H _ hy)
 have cont:Continuous (finiteTest y):=by unfold finiteTest;fun_prop
 obtain ⟨p0,hp0,e0⟩:=intermediate_value_Ioo' (f:=finiteTest y) (show u0L≤u0H by norm_num [u0L,u0H]) cont.continuousOn
   (show 0∈Ioo (finiteTest y u0H) (finiteTest y u0L) by constructor <;> linarith only [sign_u0L hy,sign_u0H hy])
 obtain ⟨p1,hp1,e1⟩:=intermediate_value_Ioo (f:=finiteTest y) (show u1L≤u1H by norm_num [u1L,u1H]) cont.continuousOn
   (show 0∈Ioo (finiteTest y u1L) (finiteTest y u1H) by constructor <;> linarith only [sign_u1L hy,sign_u1H hy])
 obtain ⟨p2,hp2,e2⟩:=intermediate_value_Ioo' (f:=finiteTest y) (show u2L≤u2H by norm_num [u2L,u2H]) cont.continuousOn
   (show 0∈Ioo (finiteTest y u2H) (finiteTest y u2L) by constructor <;> linarith only [sign_u2L hy,sign_u2H hy])
 have c0:p0∈Ioo (-5:ℝ) (-4):=⟨lt_trans (by norm_num [u0L]) hp0.1,lt_trans hp0.2 (by norm_num [u0H])⟩
 have q0:p0=a:=by
  rcases (all _).mp e0 with qa|qb|qc <;> first | assumption | (rcases ha with ⟨ha1,ha2⟩;rcases hb with ⟨hb1,hb2⟩;rcases hc with ⟨hc1,hc2⟩;rcases c0 with ⟨hx,hz⟩;linarith)
 have c1:p1∈Ioo (0:ℝ) 1:=⟨lt_trans (by norm_num [u1L]) hp1.1,lt_trans hp1.2 (by norm_num [u1H])⟩
 have q1:p1=b:=by
  rcases (all _).mp e1 with qa|qb|qc <;> first | assumption | (rcases ha with ⟨ha1,ha2⟩;rcases hb with ⟨hb1,hb2⟩;rcases hc with ⟨hc1,hc2⟩;rcases c1 with ⟨hx,hz⟩;linarith)
 have c2:p2∈Ioo (1:ℝ) 2:=⟨lt_trans (by norm_num [u2L]) hp2.1,lt_trans hp2.2 (by norm_num [u2H])⟩
 have q2:p2=c:=by
  rcases (all _).mp e2 with qa|qb|qc <;> first | assumption | (rcases ha with ⟨ha1,ha2⟩;rcases hb with ⟨hb1,hb2⟩;rcases hc with ⟨hc1,hc2⟩;rcases c2 with ⟨hx,hz⟩;linarith)
 rw [q0] at hp0;rw [q1] at hp1;rw [q2] at hp2;exact ⟨hy,a,hp0,b,hp1,c,hp2,all⟩
#print axioms tight_positions
end
end StructureCompetition.Physical45.CompensationRoots.RealBox
