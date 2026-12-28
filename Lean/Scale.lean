module
public import Chain
import Mathlib.Data.Nat.Choose.Bounds
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula
open Real

def Q (r n : ℕ) := (2*k r n+R r n).choose (R r n)
def L (x : ℕ) := (x+(4*x^4+2)*x^6).choose x

theorem sizes (hr : 3 ≤ r) (hn : r ≤ n) :
    27 ≤ N r n ∧ D r n ≤ N r n ∧ R r n ≤ N r n ^ 2 := by
  have hn3 : 3 ≤ n := hr.trans hn
  have h3 : n^3 ≤ N r n := Nat.pow_le_pow_right (by omega) hr
  have hD : D r n ≤ N r n := by
    unfold D N
    clear h3
    induction r,hr using Nat.le_induction with
    | base => rw [show (3:ℕ).choose 2 = 3 by decide];nlinarith [Nat.mul_le_mul_left (n^2) hn3]
    | succ r hr ih =>
      have hb : r ≤ r.choose 2 := by
        rw [Nat.choose_two_right,Nat.le_div_iff_mul_le (by decide : 0 < 2)]
        exact Nat.mul_le_mul_left _ (by omega)
      rw [Nat.choose_succ_succ' r 1,Nat.choose_one_right,pow_succ]
      calc
        _ ≤ (r.choose 2 * n^2)*n := by
          rw [add_mul]
          nlinarith [Nat.mul_le_mul_right (n^2) hb, Nat.mul_le_mul_left (r.choose 2*n^2) hn3]
        _ ≤ _ := Nat.mul_le_mul_right _ (ih (by omega))
  refine ⟨le_trans (show 3^3 ≤ n^3 from Nat.pow_le_pow_left hn3 _) h3,hD,?_⟩
  unfold R
  rw [sq]
  exact Nat.mul_le_mul (le_trans (by nlinarith [Nat.mul_le_mul_left (n^2) hn3]) h3) hD

theorem qBounds (hr : 3 ≤ r) (hn : r ≤ n) :
    n ≤ Q r n ∧ Q r n ≤ (N r n)^(7*N r n^2) := by
  obtain ⟨hx,_,hy⟩ := sizes hr hn
  have hd := Nat.choose_pos (show 2 ≤ r by omega)
  have hn' : 0 < n := by omega
  have hR : n ≤ R r n := by
    have hd' : 0 < D r n := by unfold D;positivity
    exact (show n ≤ 1+r*n by nlinarith).trans (Nat.le_mul_of_pos_right _ hd')
  have hk : 0 < k r n := by unfold k;positivity
  unfold Q
  constructor
  · refine le_trans ?_ (Nat.choose_le_choose (R r n)
      (show R r n+1 ≤ 2*k r n+R r n by omega))
    rw [Nat.choose_succ_self_right];omega
  · refine (Nat.choose_le_pow _ _).trans ?_
    rw [pow_mul]
    have h2 := Nat.pow_le_pow_right (n := N r n) (by omega) (show 2 ≤ 6 by decide)
    have h7 : 2*k r n+R r n ≤ N r n^7 := by
      unfold k;nlinarith [Nat.mul_le_mul_left (N r n ^ 6) hx]
    exact (Nat.pow_le_pow_left h7 _).trans (Nat.pow_le_pow_right (by positivity) hy)

theorem lBound {x : ℕ} (hx : 27 ≤ x) : L x ≤ x^(11*x) := by
  refine (Nat.choose_le_pow _ _).trans ?_
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have h1 := Nat.pow_le_pow_right (n := x) (by omega) (show 1 ≤ 10 by decide)
  have h6 := Nat.pow_le_pow_right (n := x) (by omega) (show 6 ≤ 10 by decide)
  rw [pow_one] at h1
  nlinarith [Nat.mul_le_mul_left (x^10) hx]

theorem amplification {x : ℕ} (hx : 27 ≤ x) :
    ((x:ℝ)^(7*x^2))^4 * (x:ℝ)^(11*x) ≤
      (1+1/(4*(x:ℝ)^2))^(2*x^6) := by
  have h : (27:ℝ) ≤ x := by exact_mod_cast hx
  have hp : 0 < (x:ℝ) := by linarith
  have h8 : log 8 ≤ 3 := by
    rw [show (8:ℝ) = 2^3 by norm_num,log_pow]
    norm_num;linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hu : log x ≤ (x:ℝ)/5 := by
    have hl := log_le_sub_one_of_pos (show 0 < (x:ℝ)/8 by positivity)
    rw [log_div hp.ne' (by norm_num)] at hl
    linarith
  let z := 1+1/(4*(x:ℝ)^2)
  have hz : 0 < z := by unfold z;positivity
  have hl : 1/(8*(x:ℝ)^2) ≤ log z := by
    have hi := log_le_sub_one_of_pos (inv_pos.mpr hz)
    rw [log_inv] at hi
    have he : z⁻¹ = 4*(x:ℝ)^2/(4*(x:ℝ)^2+1) := by unfold z;field_simp
    rw [he] at hi
    have hab : 1/(8*(x:ℝ)^2) ≤ 1-4*(x:ℝ)^2/(4*(x:ℝ)^2+1) := by
      field_simp
      nlinarith
    linarith
  apply (log_le_log_iff (by positivity) (pow_pos hz _)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow]
  push_cast
  calc
    _ = (28*(x:ℝ)^2+11*x)*log x := by ring
    _ ≤ (28*(x:ℝ)^2+11*x)*(x/5) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ (x:ℝ)^4/4 := by
      have ha : 28*(x:ℝ)+11 ≤ 5*(x:ℝ)^2/4 := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg (x:ℝ))]
    _ = 2*(x:ℝ)^6*(1/(8*(x:ℝ)^2)) := by field_simp;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

theorem amplifyQ (hr : 3 ≤ r) (hn : r ≤ n) :
    (Q r n:ℝ)^4 * (L (N r n):ℝ) ≤
      (1+1/(4*(N r n:ℝ)^2))^(2*k r n) := by
  have hx := (sizes hr hn).1
  refine le_trans ?_ (amplification hx)
  exact mul_le_mul (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast (qBounds hr hn).2) _) (by exact_mod_cast lBound hx)
    (by positivity) (by positivity)

end Formula
end
end
end Multipartite
