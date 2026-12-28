module
public import BudgetRows
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

def toll (X : Table r n) (v : Costs r n) (e : ℝ) (i a j b) := risk X v i a j b / e

theorem tollBound (X : Table r n) (v : Costs r n) {e L : ℝ} (he : 0 < e) (hl : 0 ≤ L)
    (w : Fin r → Fin n → ℝ) (hw : ∀ i a,0 ≤ w i a) (i j)
    (hi : ∀ a,w i a ≤ L/n) (hj : ∀ a,w j a ≤ L/n) :
    ∑ a,w i a*(∑ b,w j b*charge (toll X v e) i a j b) ≤
      (L/n)^2*(2/e)*expense X v := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (riskSum X v i j) (by positivity : 0 ≤ (L/n)^2*(2/e)))
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro b _
  rw [charge,toll,toll,riskSwap X v j b i a]
  have hh := mul_le_mul (hi a) (hj b) (hw j b) (by positivity)
  convert mul_le_mul_of_nonneg_right hh (div_nonneg
    (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (riskPos X v i a j b)) he.le) using 1 <;> ring

theorem tollCovers (X : Table r n) (v : Costs r n) {e : ℝ} (he : 0 < e)
    (i a j b) (h : b ∉ avoid X e i a j) :
    edgeCost v i a j b ≤ toll X v e i a j b := by
  have hb : e ≤ X.val i a j b := by simpa [avoid] using h
  refine (le_abs_self _).trans ((le_div_iff₀ he).mpr ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)

theorem tollDiagonal (X : Table r n) (v : Costs r n) (e : ℝ) (i a) : toll X v e i a i a = 0 := by
  simp [toll,risk,edgeCost]

theorem avoidSwap (X : Table r n) (e : ℝ) (i a j b) :
    a ∈ avoid X e j b i → b ∈ avoid X e i a j := by
  simp [avoid,X.symm j b i a]

end Formula
end
end
end Multipartite
