module
public import Separation
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Sample
open Formula Real

structure Draw (r m : ℕ) (C p : ℝ) where
  T : Table r m
  Y : Price r m
  d : Rows r m
  e : Rows r m
  error : ℝ
  nonneg : 0 ≤ error
  floor : ∀ i x,p ≤ d i x
  pos : ∀ i x,0 ≤ e i x
  cost : ∀ i,mean (e i) ≤ error
  rows : ∀ i x j,i ≠ j → |d i x-avg T i x j| ≤ e i x
  bounded : ∀ q x y,|Y q x y| ≤ C
  valid : feasible Y

def Stratified : Prop := ∀ r : ℕ,3 ≤ r → ∃ C : ℝ, 0 ≤ C ∧ threshold r < 1 ∧
    ∀ η : ℝ,0 < η → ∀ᶠ m : ℕ in atTop,∀ τ : ℝ,0 ≤ τ → τ ≤ 1 →
    ∀ K : ℝ,0 ≤ K → ∃ s : Draw r m C (threshold r-2*τ),
      value s.Y s.T + K*s.error ≤ -τ/(1+τ) + K*(η/√(m:ℝ))

theorem fixedOfStrata (h : Stratified) : FixedParts := by
  intro r hr ε hε
  obtain ⟨C,hC,hlam,h0⟩ := h r hr
  let c := (1+threshold r)/2
  let a := (1-c)/20
  have hlam' : 0 ≤ threshold r := (ratioBounds r 1).1.trans (ratio_le hr 1)
  have ha : 0 < a := by unfold a c;linarith
  have hc : 20*a ≤ c := by unfold a c;linarith
  have hc' : c ≤ 1-20*a := by unfold a;linarith
  let K := (Fintype.card (Pair r):ℝ)*(C*8)/(a*a)
  have hK : 0 ≤ K := by unfold K;positivity
  let η := ε/(8*(K+1))
  have hη : 0 < η := by unfold η;positivity
  have hsmall : K*η < ε/4 := by
    unfold η
    field_simp
    nlinarith
  obtain ⟨M,hM⟩ := exists_nat_gt (ε^2)
  filter_upwards [h0 η hη,eventually_ge_atTop M,eventually_ge_atTop 1] with m hm hm' hm1
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm1
  have hs := sqrt_pos.2 hp
  have hbound : ε < √(m:ℝ) := lt_sqrt_of_sq_lt
    (hM.trans_le (by exact_mod_cast hm'))
  let τ := ε/(2*√(m:ℝ))
  have ht : 0 < τ := by unfold τ;positivity
  have ht' : τ ≤ 1 := by unfold τ;rw [div_le_iff₀ (by positivity)];linarith
  obtain ⟨s,hval⟩ := hm τ ht.le ht' K hK
  let b := s.error/(a*a)
  have hb : 0 ≤ b := div_nonneg s.nonneg (by positivity)
  have hneg : value s.Y s.T + Fintype.card (Pair r)*(C*(8*b)) < 0 := by
    rw [show (Fintype.card (Pair r):ℝ)*(C*(8*b)) = K*s.error by unfold b K;ring]
    refine hval.trans_lt ?_
    have hs1 : K*(η/√(m:ℝ)) < τ/2 := by
      unfold τ
      field_simp
      linarith
    have hs2 : -τ/(1+τ) ≤ -(τ/2) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hcost (i) : mean (s.e i) ≤ a*a*b := by
    unfold b
    rw [mul_div_cancel₀ _ (by positivity : a*a ≠ 0)]
    exact s.cost i
  have hl := repairCertificate hr hm1 ha hc hc' hb
    (show threshold r-2*τ ≤ c by unfold c;linarith) s.floor s.pos hcost s.rows hC s.bounded s.valid hneg
  have h1 : √(m:ℝ)*(2*τ) = ε := by unfold τ;field_simp
  exact (mul_le_mul_of_nonneg_left (by linarith : threshold r-W r m ≤ 2*τ) hs.le).trans_eq h1

end Sample
end
end
end Multipartite
