module
public import Transfer
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Algebra.Order.Round
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Signs
open Real
variable {ι : Type} [Fintype ι]

def bit (s : Bool) : ℝ := if s then 1 else -1
def total (x : ι → ℝ) (s : ι → Bool) := ∑ i,x i * bit (s i)
def volume (ι : Type) [Fintype ι] : ℝ := Fintype.card (ι → Bool)
theorem volumePos (ι : Type) [Fintype ι] : 0 < volume ι := by
  unfold volume
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (ι → Bool))

theorem mgf (x : ι → ℝ) (a : ℝ) :
    ∑ s : ι → Bool,exp (a*total x s) ≤ volume ι * exp (a^2/2 * ∑ i,x i^2) := by
  have h (i : ι) :
      ∑ b : Bool,exp (a*(x i*bit b)) ≤ 2*exp (a^2/2*x i^2) := by
    have hc := cosh_le_exp_half_sq (a*x i)
    rw [cosh_eq,show (a*x i)^2/2 = a^2/2*x i^2 by ring] at hc
    simp [bit]
    linarith
  unfold total volume
  simp_rw [mul_sum,exp_sum]
  rw [← Fintype.prod_sum (fun i b => exp (a*(x i*bit b)))]
  refine (prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le)
    (fun i _ => h i)).trans_eq ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fun]
  simp

def encode (z : ℤ) : ℕ := if 0 ≤ z then 2*z.natAbs else 2*z.natAbs-1
theorem encodeInj : Function.Injective encode := by
  intro x y
  unfold encode
  split <;> split <;> omega

theorem encodeBound (z : ℤ) : (encode z : ℝ) ≤ 2*|(z:ℝ)| := by
  rw [← Int.cast_abs,← Nat.cast_natAbs]
  exact_mod_cast (show encode z ≤ 2*z.natAbs by unfold encode;split <;> omega)

def code (d x : ℝ) := encode (round (x/(8*d)))

theorem close {d x y : ℝ} (hd : 0 < d) (h : code d x = code d y) : |x-y| ≤ 8*d := by
  have eq := encodeInj h
  change round (x/(8*d)) = round (y/(8*d)) at eq
  have hx := abs_sub_round (x/(8*d))
  rw [eq] at hx
  have hy := abs_sub_round (y/(8*d))
  have hh : |x/(8*d)-y/(8*d)| ≤ 1 := by
    have h1 := abs_le.mp hx
    have h2 := abs_le.mp hy
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < 8*d),div_le_iff₀ (by positivity),
    one_mul] at hh
  exact hh

theorem charge {d : ℝ} (hd : 1 ≤ d) (x : ℝ) :
    d * code d x ≤ exp (-2*d)*(exp x + exp (-x)) := by
  let z := round (x/(8*d))
  have hp : 0 < d := by linarith
  by_cases hz : z = 0
  · change d * (encode z:ℝ) ≤ _
    rw [hz,show encode 0 = 0 by decide,Nat.cast_zero,mul_zero]
    positivity
  have h1 : (1:ℝ) ≤ |(z:ℝ)| := by
    rw [← Int.cast_abs,← Nat.cast_natAbs]
    exact_mod_cast (show 1 ≤ z.natAbs by omega)
  have h2 : |(z:ℝ)| ≤ |x|/(8*d)+1/2 := by
    have hh := abs_sub_round (x/(8*d))
    change |x/(8*d)-(z:ℝ)| ≤ _ at hh
    rw [← abs_of_pos (by positivity : 0 < 8*d),← abs_div]
    have h0 := abs_sub_le (z:ℝ) (x/(8*d)) 0
    rw [sub_zero,sub_zero,abs_sub_comm] at h0
    linarith
  have h3 := (le_div_iff₀ (by positivity : 0 < 8*d)).mp (sub_le_iff_le_add.mpr h2)
  have h4 : d * code d x ≤ -2*d+|x| := by
    change d * (encode z:ℝ) ≤ _
    nlinarith [mul_le_mul_of_nonneg_left (encodeBound z) hp.le]
  refine h4.trans ((show -2*d+|x| ≤ exp (-2*d+|x|) by
    linarith [add_one_le_exp (-2*d+|x|)]).trans ?_)
  rw [exp_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h];exact le_add_of_nonneg_right (exp_pos _).le
  · rw [abs_of_nonpos h];exact le_add_of_nonneg_left (exp_pos _).le

theorem codeMean {d : ℝ} (hd : 1 ≤ d) (x : ι → ℝ) (hx : ∑ i,x i^2 ≤ 1) :
    ∑ s : ι → Bool,d * code d (total x s) ≤ volume ι * (2*exp (-d)) := by
  refine (sum_le_sum fun s _ => charge hd (total x s)).trans ?_
  rw [← mul_sum,sum_add_distrib]
  have h1 := mgf x 1
  have h2 := mgf x (-1)
  simp only [one_mul,neg_one_mul,one_pow,neg_sq] at h1 h2
  refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (exp_pos _).le).trans ?_
  have ht := exp_le_exp.mpr (show -2*d + 1/2 * ∑ i,x i^2 ≤ -d by linarith)
  rw [exp_add] at ht
  nlinarith only [mul_le_mul_of_nonneg_left ht (volumePos ι).le]

end Signs
end
end
end Multipartite
