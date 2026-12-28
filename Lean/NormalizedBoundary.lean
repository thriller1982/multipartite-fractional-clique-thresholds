module
public import PriceDual
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

structure Certificate (r n : ℕ) (p : ℝ) where
  X : Table r n
  Y : Costs r n
  Z : Costs r n
  regular : Regular X
  repr : Representable X
  pos : ∀ i x j y,0 < X.val i x j y
  floor : ∀ i x j,i ≠ j → p ≤ avg X i x j
  valid : ∀ a,0 ≤ wordPrice Y a
  norm : expense X Y = (n:ℝ)^2
  contact : (∑ b,Y b*entry X b) = 0
  perturbs : (∑ b,Y b*Z b) = -(n:ℝ)^2
  bounded : ∀ b,|Z b| ≤ entry X b
  annihilates : ∀ x : Costs r n,wordPrice x = 0 → ∑ b,x b*Z b = 0

theorem normalizedBoundary (hr : 3 ≤ r) {p : ℝ} (hp : 0 ≤ p) (h : p < threshold r) :
    ∃ n : ℕ, 0 < n ∧ Nonempty (Certificate r n p) := by
  obtain ⟨n,hn,X,c,ht,hrep,hpos,hf,hc,h1,h2⟩ := nearBoundary hr hp h
  obtain ⟨v,hv,hm⟩ := leastExpense X (fun b => hpos _ _ _ _) c
  have h3 : 0 < ∑ b,v b := (sumInvariant hr hn hv).symm ▸ h1
  have he : 0 < expense X v := by
    obtain ⟨b,hb⟩ : ∃ b,0 < v b := by
      by_contra! h0
      exact h3.not_ge (sum_nonpos fun b _ => h0 b)
    exact sum_pos' (fun b _ => mul_nonneg (hpos _ _ _ _).le (abs_nonneg _))
      ⟨b,mem_univ _,mul_pos (hpos _ _ _ _) (abs_pos.mpr hb.ne')⟩
  obtain ⟨g,hg,hcost,hnull⟩ := priceDual hr hn X v h3 (fun w hw => hm w (hw.trans hv))
  obtain ⟨Z,hz,heq⟩ := priceVector X g hcost
  let k := (n:ℝ)^2 / expense X v
  have hk : 0 < k := by unfold k;positivity
  refine ⟨n,hn,⟨⟨X,k • v,Z,ht,hrep,hpos,hf,?_,?_,?_,?_,hz,?_⟩⟩⟩
  · intro a
    have hh : wordPrice (k • v) = k • wordPrice v := (priceMap r n).map_smul _ _
    rw [hh,hv]
    exact mul_nonneg hk.le (hc a)
  · rw [expenseScale,abs_of_pos hk]
    exact div_mul_cancel₀ _ he.ne'
  · obtain ⟨w,hw⟩ := signedJ hr hn ht
    have hv' : evalJ w (wordPrice v) = evalJ w (wordPrice c) := by rw [hv]
    rw [evalWord hw,evalWord hw] at hv'
    have h0 : 0 < (n:ℝ) := by exact_mod_cast hn
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum]
    rw [mul_left_cancel₀ (pow_ne_zero _ h0.ne') hv',h2,mul_zero]
  · rw [← heq,map_smul,hg,smul_eq_mul,mul_neg,div_mul_cancel₀ _ he.ne']
  · intro x hx
    rw [← heq,hnull x hx]

end Formula
end
end
end Multipartite
