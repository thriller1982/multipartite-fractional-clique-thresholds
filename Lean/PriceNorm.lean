module
public import Touching
public import Mathlib.Analysis.Convex.Cone.Extension
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

abbrev Costs (r n : ℕ) := Double r n → ℝ

def expense (X : Table r n) (v : Costs r n) := ∑ b,entry X b * |v b|

theorem expenseNonneg (X : Table r n) (v : Costs r n) : 0 ≤ expense X v :=
  sum_nonneg fun _ _ => mul_nonneg (X.bounds _ _ _ _).1 (abs_nonneg _)

theorem expenseScale (X : Table r n) (v : Costs r n) (a : ℝ) :
    expense X (a • v) = |a| * expense X v := by
  simp only [expense,Pi.smul_apply,smul_eq_mul,abs_mul,mul_sum]
  exact sum_congr rfl fun b _ => by ring

theorem expenseAdd (X : Table r n) (v w : Costs r n) :
    expense X (v+w) ≤ expense X v+expense X w := by
  unfold expense
  rw [← sum_add_distrib]
  exact sum_le_sum fun b _ => by
    rw [← mul_add];exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (X.bounds _ _ _ _).1

theorem leastExpense (X : Table r n) (hp : ∀ b,0 < entry X b) (v : Costs r n) :
    ∃ y : Costs r n,wordPrice y = wordPrice v ∧
      ∀ w : Costs r n,wordPrice w = wordPrice v → expense X y ≤ expense X w := by
  let B := fun b => expense X v / entry X b
  let S := Set.Icc (-B) B ∩ {w | priceMap r n w = priceMap r n v}
  have hc : IsCompact S := isCompact_Icc.inter_right
    (isClosed_eq (priceMap r n).continuous_of_finiteDimensional continuous_const)
  have hm (w : Costs r n) (he : wordPrice w = wordPrice v) (hw : expense X w ≤ expense X v) :
      w ∈ S := by
    have h (b) : |w b| ≤ B b := by
      apply (le_div_iff₀' (hp b)).mpr
      exact le_trans (single_le_sum (s := univ) (f := fun t => entry X t * |w t|)
        (fun t _ => mul_nonneg (hp t).le (abs_nonneg _)) (mem_univ b)) hw
    exact ⟨⟨fun b => (abs_le.mp (h b)).1,fun b => (abs_le.mp (h b)).2⟩,he⟩
  have hcont : Continuous (expense X) :=
    continuous_finsetSum _ fun b _ => continuous_const.mul (continuous_apply b).abs
  obtain ⟨y,hy,hy'⟩ := hc.exists_isMinOn ⟨v,hm v rfl le_rfl⟩ hcont.continuousOn
  refine ⟨y,hy.2,fun w he => ?_⟩
  rcases le_total (expense X w) (expense X v) with h|h
  · exact hy' (hm w he h)
  exact (hy' (hm v rfl le_rfl)).trans h

theorem sumInvariant (hr : 3 ≤ r) (hn : 0 < n) {v w : Costs r n}
    (h : wordPrice v = wordPrice w) : ∑ b,v b = ∑ b,w b := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  apply mul_right_cancel₀ (pow_ne_zero (r-2) hp.ne')
  rw [← priceMass hr hn,← priceMass hr hn,h]

theorem priceExtension (X : Table r n) (S : Submodule ℝ (Costs r n))
    (f : S →ₗ[ℝ] ℝ) (hf : ∀ x : S,f x ≤ expense X x) :
    ∃ g : Costs r n →ₗ[ℝ] ℝ,(∀ x : S,g x = f x) ∧ ∀ x,g x ≤ expense X x := by
  exact exists_extension_of_le_sublinear ⟨S,f⟩ (expense X)
    (fun c hc x => by rw [expenseScale,abs_of_pos hc]) (expenseAdd X) hf

end Formula
end
end
end Multipartite
