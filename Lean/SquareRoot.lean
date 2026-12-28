module
public import Discrepancy
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

open Real Signs

theorem allPartsSampling (hr : 3 ≤ r) (h : r ≤ m) (hm : 64 ≤ m) :
    √(m:ℝ)*(threshold r-W r m) ≤ 40960000 := by
  have hp : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hu : root (288/(r:ℝ)) ≤ 2 := by
    apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (by norm_num)
    rw [rootPow (by positivity),div_le_iff₀ (by positivity)]
    linarith
  have hh := Transfer.samplingBound hr h hm (by norm_num : (0:ℝ) < 5120)
    (halves hr (by linarith))
  linarith

theorem squareRootBound (hm : 64 ≤ m) : √(m:ℝ)*E m ≤ 40960005 := by
  have hp : (64:ℝ) ≤ m := by exact_mod_cast hm
  have h0 : 0 < (m:ℝ) := by linarith
  have h1 := sqrt_pos.2 h0
  have h8 : 8 ≤ √(m:ℝ) := by nlinarith [sq_sqrt h0.le]
  have he : √(m:ℝ)*(33/m) ≤ 5 := by
    rw [← mul_div_assoc,div_le_iff₀ h0]
    nlinarith [sq_sqrt h0.le]
  rw [← le_div_iff₀' h1]
  apply uniformUpper (by omega)
  · rw [le_div_iff₀' h1]
    have ht := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 33) h0.le) h1.le
    linarith
  intro r hr h
  rw [le_div_iff₀' h1]
  have hh := mul_le_mul_of_nonneg_left (rounding r m hr hm) h1.le
  unfold gap
  linarith [allPartsSampling hr h hm]

theorem squareRootRate : RootRate := ⟨40960005,by norm_num,fun _ => squareRootBound⟩

theorem compareOnly (h : Formula.Comparisons) : Comparison :=
  matchBounded squareRootRate (boundedScores rounding squareRootRate
    (momentOfProfile (profileFromTrace (Formula.traceOfComparisons h))))

theorem uniformOnly (h : Sample.Stratified) : UniformRate :=
  uniformOfSampling rounding (Sample.fixedOfStrata h) growing

end
end
end Multipartite
