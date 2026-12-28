module
public import PriceNorm
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

def multiples (v : Costs r n) : Submodule ℝ (Costs r n) where
  carrier := {x | ∃ a : ℝ,priceMap r n x = a • priceMap r n v}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,by rw [map_add,ha,hb,add_smul]⟩
  smul_mem' := by
    rintro a x ⟨b,hb⟩
    exact ⟨a*b,by rw [map_smul,hb,mul_smul]⟩

theorem priceDual (hr : 3 ≤ r) (hn : 0 < n) (X : Table r n)
    (v : Costs r n) (hp : 0 < ∑ b,v b)
    (hm : ∀ w : Costs r n,wordPrice w = wordPrice v → expense X v ≤ expense X w) :
    ∃ g : Costs r n →ₗ[ℝ] ℝ,g v = -expense X v ∧ (∀ x,g x ≤ expense X x) ∧
      ∀ x,wordPrice x = 0 → g x = 0 := by
  let k := -expense X v / (∑ b,v b)
  let f : multiples v →ₗ[ℝ] ℝ := {
    toFun := fun x => k*(∑ b,x.val b)
    map_add' := by intros;simp [sum_add_distrib,mul_add]
    map_smul' := by intros;simp [mul_sum,mul_left_comm] }
  have he {x : Costs r n} {a : ℝ} (h : priceMap r n x = a • priceMap r n v) :
      k*(∑ b,x b) = a*(-expense X v) := by
    rw [← map_smul] at h
    rw [sumInvariant hr hn (v := x) (w := a • v) h]
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sum]
    unfold k
    field_simp
  have hf (x : multiples v) : f x ≤ expense X x := by
    obtain ⟨a,ha⟩ := x.property
    change k*(∑ b,x.val b) ≤ _
    rw [he ha]
    by_cases h : a = 0
    · rw [h,zero_mul];exact expenseNonneg _ _
    have hu : priceMap r n (a⁻¹ • x.val) = priceMap r n v := by
      rw [map_smul,ha,inv_smul_smul₀ h]
    have hl := hm _ hu
    rw [expenseScale,abs_inv,inv_mul_eq_div] at hl
    have hh := (le_div_iff₀ (abs_pos.mpr h)).mp hl
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs a) (expenseNonneg X v)]
  obtain ⟨g,hg,hb⟩ := priceExtension X _ f hf
  refine ⟨g,?_,hb,fun x hx => ?_⟩
  · have hv : priceMap r n v = (1:ℝ) • priceMap r n v := by simp
    exact (hg ⟨v,1,hv⟩).trans ((he hv).trans (one_mul _))
  have h0 : priceMap r n x = (0:ℝ) • priceMap r n v := by rw [zero_smul];exact hx
  exact (hg ⟨x,0,h0⟩).trans ((he h0).trans (zero_mul _))

theorem priceVector (X : Table r n) (g : Costs r n →ₗ[ℝ] ℝ)
    (hg : ∀ x,g x ≤ expense X x) :
    ∃ Z : Costs r n,(∀ b,|Z b| ≤ entry X b) ∧ ∀ x,g x = ∑ b,x b*Z b := by
  let Z := fun b => g (Pi.single b 1)
  refine ⟨Z,fun b => ?_,fun x => ?_⟩
  · have he : expense X (Pi.single b 1) = entry X b := by
      unfold expense
      rw [sum_eq_single_of_mem b (mem_univ _)]
      · simp
      intro t _ ht
      simp [ht]
    have h := hg (-(Pi.single b 1))
    rw [map_neg,← neg_one_smul ℝ (Pi.single b 1),expenseScale,he,abs_neg,abs_one,one_mul] at h
    exact abs_le.mpr ⟨neg_le.mp h,(hg _).trans_eq he⟩
  have hx : (∑ b,x b • (Pi.single b 1 : Costs r n)) = x := by
    ext b
    simp [Pi.single_apply]
  conv_lhs => rw [← hx,map_sum]
  simp [Z]

end Formula
end
end
end Multipartite
