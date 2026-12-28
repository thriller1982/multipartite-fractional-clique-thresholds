module
public import DirectedPrice
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

def risk (X : Table r n) (v : Costs r n) (i : Fin r) (a : Fin n) (j : Fin r) (b : Fin n) :=
  X.val i a j b * |edgeCost v i a j b|

theorem riskPos (X : Table r n) (v : Costs r n) (i a j b) :
    0 ≤ risk X v i a j b := mul_nonneg (X.bounds _ _ _ _).1 (abs_nonneg _)

theorem riskSwap (X : Table r n) (v : Costs r n) (i a j b) :
    risk X v i a j b = risk X v j b i a := by
  rw [risk,risk,X.symm,edgeSwap]

theorem riskSum (X : Table r n) (v : Costs r n) (i j) :
    ∑ a,∑ b,risk X v i a j b ≤ expense X v := by
  have hl (i j : Fin r) (h : i < j) : ∑ a,∑ b,risk X v i a j b ≤ expense X v := by
    unfold expense
    rw [Fintype.sum_prod_type]
    refine le_trans ?_ (single_le_sum (s := univ) ?_ (mem_univ (⟨(i,j),h⟩ : Pair r)))
    all_goals first
      | exact fun _ _ => sum_nonneg fun _ _ => mul_nonneg (X.bounds _ _ _ _).1 (abs_nonneg _)
      | simp [risk,edgeCost,indexOfEdge,h,h.ne,Fintype.sum_prod_type,entry]
  rcases lt_trichotomy i j with h|h|h
  · exact hl i j h
  · subst j;simpa [risk,edgeCost] using expenseNonneg X v
  rw [sum_comm]
  exact (sum_le_sum fun b _ => sum_le_sum fun a _ => (riskSwap X v i a j b).le).trans (hl j i h)

def loadRow (X : Table r n) (v : Costs r n) (i : Fin r) (a : Fin n) :=
  ∑ j,∑ b,risk X v i a j b

theorem loadNonneg (X : Table r n) (v : Costs r n) (i a) :
    0 ≤ loadRow X v i a := sum_nonneg fun _ _ => sum_nonneg fun _ _ => riskPos _ _ _ _ _ _

theorem loadSum (X : Table r n) (v : Costs r n) (i) :
    ∑ a,loadRow X v i a ≤ r*expense X v := by
  unfold loadRow
  rw [sum_comm]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) fun j _ => riskSum X v i j

def avoid (X : Table r n) (e : ℝ) (i : Fin r) (a : Fin n) (j : Fin r) :=
  univ.filter fun b => X.val i a j b < e

theorem avoidMass {X : Table r n} {p e L : ℝ} (he : e < 1) (hl : 0 ≤ L)
    (hL : L*(1-p) ≤ 1-e) (hn : 0 < n) (i a j)
    (hf : p ≤ avg X i a j) (w : Fin n → ℝ) (hw : ∀ b,w b ≤ L/n) :
    ∑ b ∈ avoid X e i a j,w b ≤ 1 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : (1-e)*(∑ b ∈ avoid X e i a j,w b) ≤ (L/n)*(∑ b,(1-X.val i a j b)) := by
    rw [mul_sum,mul_sum]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_)
    · intro b hb
      have h := (mem_filter.mp hb).2
      exact (mul_le_mul_of_nonneg_left (hw b) (by linarith : 0 ≤ 1-e)).trans
        (by nlinarith [mul_nonneg (show 0 ≤ L/n by positivity) (sub_nonneg.mpr h.le)])
    intro b _ _
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (X.bounds _ _ _ _).2)
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    div_mul_eq_mul_div] at hs
  have h1 := (le_div_iff₀ hp).mp hf
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 1-e)
  refine hs.trans ?_
  rw [div_le_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_left h1 hl,mul_le_mul_of_nonneg_right hL hp.le]

end Formula
end
end
end Multipartite
