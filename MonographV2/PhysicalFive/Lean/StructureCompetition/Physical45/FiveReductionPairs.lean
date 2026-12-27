module
public import StructureCompetition.Physical45.FiveReductionRoots
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction
noncomputable section
def divided {R : Type*} [CommRing R] (x y : R) : R := (-1231354741146825635980191)*(x^0*y^0)+(7402068733806962289114560)*(x^0*y^1+x^1*y^0)+(16076826596218689012596400)*(x^0*y^2+x^1*y^1+x^2*y^0)+(-58221327088054914856704000)*(x^0*y^3+x^1*y^2+x^2*y^1+x^3*y^0)+(35449801616994798711040000)*(x^0*y^4+x^1*y^3+x^2*y^2+x^3*y^1+x^4*y^0)
theorem divided_difference {R : Type*} [CommRing R] (x y : R) :
 (x-y)*divided x y=markNum x-markNum y := by unfold divided markNum;ring
theorem divided_transfer {x y : ℝ} {u v : E} (hx : Red x u) (hy : Red y v) :
 Red (divided x y) (divided u v) := by
 unfold divided
 repeat' first | apply Red.add | apply Red.mul | apply Red.pow | exact hx | exact hy | exact Red.neg (Red.of_nat _) | exact Red.of_nat _
theorem marked_pair_stays_distinct {x y : ℝ} {u v : E}
 (hx : marks5 x=0) (hy : marks5 y=0) (hne : x≠y) (hu : Red x u) (hv : Red y v) : u≠v := by
 have id := divided_difference x y
 rw [mark_num_real hx,mark_num_real hy,sub_zero] at id
 have hr := divided_transfer hu hv
 rw [(mul_eq_zero.mp id).resolve_left (sub_ne_zero.mpr hne)] at hr
 intro eq;subst v
 have hd := hr.zero_right
 rcases mark_classes hx hu with h|h|h|h|h <;> rw [h] at hd
 · unfold divided at hd
   exact one_ne_zero (α:=E) (by linear_combination (1343)*hd+(-84139356687280574219103655218775140998)*zero2917)
 · unfold divided at hd
   exact one_ne_zero (α:=E) (by linear_combination (-484)*hd+(40708543941658556952775520105450624321)*zero2917)
 · unfold divided at hd
   exact one_ne_zero (α:=E) (by linear_combination (977)*hd+(-341490900842663574446131135916783406656)*zero2917)
 · unfold divided at hd
   exact one_ne_zero (α:=E) (by linear_combination (1098)*hd+(-1114530772091588006255651729852196026453)*zero2917)
 · unfold divided at hd
   exact one_ne_zero (α:=E) (by linear_combination (-17)*hd+(34196322009758280797552243234455450842)*zero2917)
theorem physical_all_residues {k x y : ℝ} (hk : k^3=alpha5) (hx : marks5 x=0)
 (hy : marks5 y=0) (hn : x≠y) :
 ∃ a b c:E, Red k a ∧ Red x b ∧ Red y c ∧ b≠c ∧
 (a=151 ∨ a=473 ∨ a=2293) ∧
 (b=1008 ∨ b=1085 ∨ b=1549 ∨ b=2022 ∨ b=2399) ∧
 (c=1008 ∨ c=1085 ∨ c=1549 ∨ c=2022 ∨ c=2399) := by
 obtain ⟨a,ha⟩:=scale_red hk
 obtain ⟨b,hb⟩:=mark_red hx
 obtain ⟨c,hc⟩:=mark_red hy
 exact ⟨a,b,c,ha,hb,hc,marked_pair_stays_distinct hx hy hn hb hc,
   scale_classes hk ha,mark_classes hx hb,mark_classes hy hc⟩
#print axioms physical_all_residues
end
end StructureCompetition.Physical45.Radial.FiveReduction
