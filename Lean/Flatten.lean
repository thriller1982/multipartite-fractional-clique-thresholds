module
public import Interior
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula
open MvPolynomial

theorem damp (m : ℕ) {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) :
    (1-q)^m*(1+m*q) ≤ 1 := by
  have hh := one_add_mul_le_pow (show -2 ≤ q by linarith) m
  refine (mul_le_mul_of_nonneg_left hh (pow_nonneg (by linarith : 0 ≤ 1-q) _)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)

theorem flattenNonneg {b : ℕ} (hb : 1 ≤ b) {q y : ℝ} (hq : y^2 ≤ q) (hu : q ≤ 1) :
    0 ≤ (b:ℝ)⁻¹ + (1-((b:ℝ)⁻¹)^2)*(1-q)^(b^4)*(y-(b:ℝ)⁻¹) := by
  have h1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hp : (0:ℝ) < b := by linarith
  have hi := inv_le_one_of_one_le₀ h1
  have hi' : 0 ≤ (b:ℝ)⁻¹ := by positivity
  have hw : 0 ≤ 1-((b:ℝ)⁻¹)^2 := by nlinarith
  have hd := damp (b^4) ((sq_nonneg y).trans hq) hu
  push_cast at hd
  by_cases hy : (b:ℝ)⁻¹ ≤ y
  · exact add_nonneg hi' (mul_nonneg (mul_nonneg hw
      (pow_nonneg (by linarith) _)) (by linarith))
  have hz : (1-((b:ℝ)⁻¹)^2)*((b:ℝ)⁻¹-y) ≤ (b:ℝ)⁻¹*(1+(b:ℝ)^4*q) := by
    refine le_trans (b := (b:ℝ)⁻¹*(1+(b:ℝ)^4*y^2)) ?_
      (mul_le_mul_of_nonneg_left (by gcongr) hi')
    field_simp
    rcases le_total y 0 with h|h
    · nlinarith only [sq_nonneg ((b:ℝ)^3*y+1),sq_nonneg ((b:ℝ)^3*y),mul_nonpos_of_nonneg_of_nonpos hp.le h]
    · nlinarith only [sq_nonneg ((b:ℝ)^3*y),mul_nonneg (mul_nonneg hp.le h)
        (show 0 ≤ (b:ℝ)^2-1 by nlinarith)]
  have hh := mul_le_mul_of_nonneg_left hz (pow_nonneg (sub_nonneg.mpr hu) (b^4))
  linarith only [hh,mul_le_mul_of_nonneg_left hd hi']

def residual (z : Word r n → ℝ) :=
  ∑ a,(z a - eval z (project a))^2

theorem flatEval (z : Word r n → ℝ) (a : Word r n) :
    eval z (flatten a) = (N r n : ℝ)⁻¹ +
      (1-((N r n : ℝ)⁻¹)^2)*(1-residual z)^(N r n^4)*
      (eval z (project a)-(N r n : ℝ)⁻¹) := by
  simp [flatten,residual]

theorem flatNonneg (hn : 0 < n) {z : Word r n → ℝ} (hz : Urn.simplex z)
    (he : residual z ≤ 1) (a : Word r n) : 0 ≤ eval z (flatten a) := by
  rw [flatEval]
  have hp : 1 ≤ N r n := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hn.ne')
  have ha : (z a - eval z (project a))^2 ≤ residual z :=
    single_le_sum (f := fun i => (z i - eval z (project i))^2)
      (fun i _ => sq_nonneg _) (mem_univ a)
  have h1 : (1:ℝ) ≤ N r n := by exact_mod_cast hp
  have hi := inv_le_one_of_one_le₀ h1
  have hi' : 0 ≤ (N r n : ℝ)⁻¹ := by positivity
  have hw : 0 ≤ 1-((N r n:ℝ)⁻¹)^2 := by nlinarith
  have hq : (- (z a - eval z (project a)))^2 ≤ residual z := by rwa [neg_sq]
  refine (flattenNonneg hp hq he).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (by linarith [hz.1 a]) (mul_nonneg hw (pow_nonneg (sub_nonneg.mpr he) _)))

theorem residualBound {z : Word r n → ℝ} (hz : Urn.simplex z)
    (h : ∑ a,(z a-eval z (project a))*eval z (project a) = 0) :
    residual z ≤ 1 := by
  have hh : residual z + 2*(∑ a,(z a-eval z (project a))*eval z (project a)) ≤ ∑ a,z a := by
    unfold residual
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    nlinarith [hz.1 a,Urn.simplexBound hz a,sq_nonneg (eval z (project a))]
  simpa [h,hz.2] using hh

theorem flatSimplex {z : Word r n → ℝ} (hn : 0 < n) (hz : Urn.simplex z)
    (hm : ∑ a,eval z (project a) = 1)
    (h : ∑ a,(z a-eval z (project a))*eval z (project a) = 0) :
    Urn.simplex (fun a => eval z (flatten a)) := by
  refine ⟨flatNonneg hn hz (residualBound hz h),?_⟩
  have hp : 0 < (N r n:ℝ) := by unfold N;positivity
  simp only [flatEval,sum_add_distrib,← mul_sum,sum_sub_distrib,hm,sum_const,
    card_univ,cardWord,nsmul_eq_mul,mul_inv_cancel₀ hp.ne',sub_self,mul_zero,add_zero]

end Formula
end
end
end Multipartite
