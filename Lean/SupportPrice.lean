module
public import Evaluation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

def priceMap (r n : ℕ) : (Double r n → ℝ) →ₗ[ℝ] (Word r n → ℝ) where
  toFun := wordPrice
  map_add' x y := by ext;simp [wordPrice,add_mul,sum_add_distrib]
  map_smul' x y := by ext;simp [wordPrice,mul_sum,mul_assoc]

def sectionSet (r n : ℕ) : Set (Word r n → ℝ) :=
  (Set.Icc 0 (fun _ => 1) ∩ {z | ∑ a,z a = 1}) ∩ (priceMap r n).range

theorem compactSection (r n : ℕ) : IsCompact (sectionSet r n) := by
  refine (isCompact_Icc.inter_right ?_).inter_right
    (LinearMap.range (priceMap r n)).isClosed_of_finiteDimensional
  exact isClosed_eq (continuous_finsetSum _ fun a _ => continuous_apply a) continuous_const

theorem normPrice (hn : 0 < n) (c : Double r n → ℝ) (hc : ∀ a,0 < wordPrice c a) :
    ∃ s : ℝ,0 < s ∧ wordPrice (s • c) ∈ sectionSet r n := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let L := ∑ a,wordPrice c a
  have hl : 0 < L := sum_pos (fun a _ => hc a) univ_nonempty
  have he : wordPrice (L⁻¹ • c) = L⁻¹ • wordPrice c := (priceMap r n).map_smul _ _
  refine ⟨L⁻¹,by positivity,⟨?_,?_⟩,L⁻¹ • c,rfl⟩
  · rw [he]
    constructor
    · intro a
      exact mul_nonneg (by positivity) (hc a).le
    · intro a
      exact (inv_mul_le_iff₀ hl).mpr (by
        rw [mul_one]
        exact single_le_sum (s := univ) (fun i _ => (hc i).le) (mem_univ a))
  rw [he]
  change ∑ a,(L⁻¹ • wordPrice c) a = 1
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sum]
  exact inv_mul_cancel₀ hl.ne'

theorem minimizingPrice (hr : 3 ≤ r) (hn : 0 < n) {T : Table r n}
    (ht : Regular T) (hb : ¬Representable T) :
    ∃ c : Double r n → ℝ,(∀ a,0 ≤ wordPrice c a) ∧ 0 < ∑ b,c b ∧
      (∑ b,c b*entry T b) < 0 ∧ ∀ y : Double r n → ℝ,(∀ a,0 < wordPrice y a) →
        (∑ b,c b*entry T b)*(∑ b,y b) ≤ (∑ b,y b*entry T b)*(∑ b,c b) := by
  obtain ⟨w,hw⟩ := signedJ hr hn ht
  obtain ⟨x,hx,hbad⟩ := wordSeparation hr hb
  obtain ⟨s,hs,hx'⟩ := normPrice hn x hx
  have hcont : Continuous (evalJ w) := continuous_const.mul
    (continuous_finsetSum _ fun u _ => continuous_const.mul (continuous_apply u.val))
  obtain ⟨_,⟨⟨hc,h1⟩,c,rfl⟩,hmin⟩ := (compactSection r n).exists_isMinOn
    ⟨_,hx'⟩ hcont.continuousOn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)^(r-2) := by positivity
  change ∑ a,wordPrice c a = 1 at h1
  rw [priceMass hr hn] at h1
  have hpos : 0 < ∑ b,c b := pos_of_mul_pos_left (by rw [h1];norm_num : 0 < (∑ b,c b)*(n:ℝ)^(r-2)) hp.le
  have hcomp (y : Double r n → ℝ) (hy : wordPrice y ∈ sectionSet r n) :
      (∑ b,c b*entry T b) ≤ ∑ b,y b*entry T b := by
    have h : evalJ w (wordPrice c) ≤ evalJ w (wordPrice y) := hmin hy
    rw [evalWord hw,evalWord hw] at h
    exact le_of_mul_le_mul_left h hp
  refine ⟨c,fun a => hc.1 a,hpos,(hcomp _ hx').trans_lt ?_,fun y hy => ?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum]
    exact mul_neg_of_pos_of_neg hs hbad
  obtain ⟨t,ht',hy'⟩ := normPrice hn y hy
  have h2 := hy'.1.2
  change ∑ a,wordPrice (t • y) a = 1 at h2
  rw [priceMass hr hn] at h2
  have h3 := mul_right_cancel₀ hp.ne' (h1.trans h2.symm)
  have h4 := hcomp _ hy'
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum] at h3 h4
  rw [h3]
  convert mul_le_mul_of_nonneg_right h4
    (show 0 ≤ ∑ b,y b by exact le_of_mul_le_mul_left (by rw [← h3,mul_zero];exact hpos.le) ht') using 1
  ring

end Formula
end
end
end Multipartite
