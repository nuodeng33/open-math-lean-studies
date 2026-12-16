import ParityOppositeNeutralHeader

noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Mixed Finset
open MAIS.CoinLine.Parity.Original
attribute [local irreducible] live stratum
set_option maxRecDepth 4096

def auditInterval (l n : ℕ) : Finset ℕ := (List.range' l n).toFinset

theorem auditInterval_mem {l n x : ℕ} :
    x ∈ auditInterval l n ↔ l≤x ∧ x<l+n := by
  rw [auditInterval,List.mem_toFinset,Length827Grid.interval]

def auditBox (a m l n : ℕ) : Finset (ℕ×ℕ) :=
  (auditInterval a m) ×ˢ (auditInterval l n)

def dotAt (P C : ℕ) (x : ℕ×ℕ) : ℤ :=
  1+(P:ℤ)*x.2+(C:ℤ)*x.1

def boxTwice (P C a m l n : ℕ) : ℤ :=
  (m:ℤ)*n*(2+(P:ℤ)*(2*(l:ℤ)+n-1)+(C:ℤ)*(2*(a:ℤ)+m-1))

theorem natInterval_card (l n : ℕ) : (auditInterval l n).card=n := by
  rw [auditInterval,List.toFinset_card_of_nodup (by simp [List.nodup_range']),List.length_range']

open private MAIS.CoinLine.Parity.SingleTail.row_moment_poly from ParityOppositeNeutralBudget in
theorem natInterval_twice_moment (a m : ℕ) :
    2*(∑ k∈auditInterval a m,(k:ℤ))=(m:ℤ)*(2*(a:ℤ)+m-1) := by
  have h := MAIS.CoinLine.Parity.SingleTail.row_moment_poly 1 0 0 a m
  norm_num at h
  have he : (List.range' a m).Nodup := by simp [List.nodup_range']
  rw [←List.sum_toFinset _ he] at h
  simp only [auditInterval,sum_add_distrib,sum_const,nsmul_eq_mul] at h ⊢
  linarith only [h]

theorem boxTwice_exact (P C a m l n : ℕ) :
    2*(∑ x∈auditBox a m l n,dotAt P C x)=boxTwice P C a m l n := by
  classical
  unfold auditBox dotAt boxTwice
  rw [Finset.sum_product]
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,
    ←Finset.mul_sum,←Finset.sum_mul,natInterval_card]
  have h0 := natInterval_twice_moment a m
  have h1 := natInterval_twice_moment l n
  ring_nf at h0 h1 ⊢
  linear_combination (n:ℤ)*(C:ℤ)*h0+(m:ℤ)*(P:ℤ)*h1

def dotAtSite (t i : Site) : ℤ := dotAt (p t) (c t) (c i,p i)

theorem dotAtSite_eq (t i : Site) : dotAtSite t i=dotZ t i := by unfold dotAtSite dotAt dotZ; ring

theorem box_sum_upper {S : Finset Site} {t : Site} {a m l n : ℕ}
    (hS : ∀ i∈S, (c i,p i) ∈ auditBox a m l n) :
    2*(∑ i∈S,dotAtSite t i) ≤ boxTwice (p t) (c t) a m l n := by
  classical
  let T := S.image (fun i : Site => (c i,p i))
  have hs : T ⊆ auditBox a m l n := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact hS i hi
  have hj : ∀ i∈S, ∀ j∈S, (c i,p i)=(c j,p j) → i=j := by
    intro i hi j hj h
    have h0 := congrArg Prod.fst h
    have h1 := congrArg Prod.snd h
    exact (encoding_bijective (p i) (c i) (encoded i).1 (encoded i).2.1
      (encoded i).2.2.1 (encoded i).2.2.2.1).unique ⟨rfl,rfl⟩ ⟨h1.symm,h0.symm⟩
  rw [←boxTwice_exact]
  have he : (∑ x∈T,dotAt (p t) (c t) x) = ∑ i∈S,dotAtSite t i := sum_image hj
  rw [←he]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs (by
    intro x hx hx'
    unfold dotAt
    positivity)) (by norm_num)

theorem box_sum_lower {S : Finset Site} {t : Site} {a m l n : ℕ}
    (hS : ∀ x∈auditBox a m l n, ∃ i∈S, (c i,p i)=x) :
    boxTwice (p t) (c t) a m l n ≤ 2*(∑ i∈S,dotAtSite t i) := by
  classical
  let T := S.image (fun i : Site => (c i,p i))
  have hs : auditBox a m l n ⊆ T := by
    intro x hx
    obtain ⟨i,hi,he⟩ := hS x hx
    exact mem_image.mpr ⟨i,hi,he⟩
  have hj : ∀ i∈S, ∀ j∈S, (c i,p i)=(c j,p j) → i=j := by
    intro i hi j hj h
    have h0 := congrArg Prod.fst h
    have h1 := congrArg Prod.snd h
    exact (encoding_bijective (p i) (c i) (encoded i).1 (encoded i).2.1
      (encoded i).2.2.1 (encoded i).2.2.2.1).unique ⟨rfl,rfl⟩ ⟨h1.symm,h0.symm⟩
  rw [←boxTwice_exact]
  have he : (∑ x∈T,dotAt (p t) (c t) x) = ∑ i∈S,dotAtSite t i := sum_image hj
  rw [←he]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs (by
    intro x hx hx'
    unfold dotAt
    positivity)) (by norm_num)

#print axioms boxTwice_exact
#print axioms box_sum_upper
#print axioms box_sum_lower
end MAIS.CoinLine.Parity.SingleTail
