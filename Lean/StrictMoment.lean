module
public import Positive
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Urn
open Formula MvPolynomial
variable {ι : Type} [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
theorem simplexBound {x : ι → ℝ} (hx : simplex x) (i : ι) : x i ≤ 1 :=
  (single_le_sum (f := x) (fun j _ => hx.1 j) (mem_univ i)).trans_eq hx.2

theorem centers {x : ι → ℝ} (hx : simplex x) (N : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : Index ι,N < mass a ∧ dist (center a) x < δ := by
  let b : ℝ := Fintype.card ι
  have hb : 1 ≤ b := by unfold b;exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos)
  let z := |N|+b+(b+1)/δ
  have hb0 : 0 < b := by linarith
  have hz : 0 < z := by unfold z;positivity
  let a : Index ι := Finsupp.equivFunOnFinite.symm fun i => ⌊z*x i⌋₊
  have h1 (i) : (a i:ℝ) ≤ z*x i := Nat.floor_le (mul_nonneg hz.le (hx.1 i))
  have h2 (i) : z*x i ≤ (a i:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have h3 := sum_le_sum (s := univ) fun i _ => h1 i
  have h4 := sum_le_sum (s := univ) fun i _ => h2 i
  have he : (∑ i,(a i:ℝ)) = size a := by simp [size]
  rw [← mul_sum,hx.2,mul_one,he] at h3
  rw [← mul_sum,hx.2,mul_one,sum_add_distrib,he,sum_const,card_univ,nsmul_eq_mul,mul_one] at h4
  have h5 : 2*z-b ≤ mass a := by unfold mass b;linarith
  have h6 : mass a ≤ 2*z+b := by unfold mass b;linarith
  have h7 : (b+1)/δ < mass a := by
    have hp : 0 < (b+1)/δ := div_pos (by linarith) hδ
    unfold z at h5;linarith [abs_nonneg N]
  have h8 : N < mass a := by
    unfold z at h5;linarith [le_abs_self N,abs_nonneg N,show 0 < (b+1)/δ by positivity]
  refine ⟨a,h8,(dist_pi_lt_iff hδ).mpr fun i => ?_⟩
  rw [Real.dist_eq]
  have hi := hx.1 i
  have hu := simplexBound hx i
  have h9 := mul_le_mul_of_nonneg_right h5 hi
  have h10 := mul_le_mul_of_nonneg_right h6 hi
  have h11 := mul_le_of_le_one_right hb0.le hu
  have h12 := (div_lt_iff₀' hδ).mp h7
  unfold center
  have hm := mpos a
  rw [abs_lt]
  constructor <;> field_simp <;> linarith [h1 i,h2 i]

omit [Nonempty ι] [Fintype ι] in
theorem evalContinuous (P : Poly ι) : Continuous (fun x : ι → ℝ => eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C];exact continuous_const
  | add p q hp hq => simp only [map_add];exact hp.add hq
  | mul_X p i hp => simp only [map_mul,eval_X];exact hp.mul (continuous_apply i)

theorem strictMoment (P : Poly ι) (h : ∀ x,simplex x → 0 ≤ eval x P)
    {x : ι → ℝ} (hx : simplex x) (hp : 0 < eval x P) :
    0 < moment (Fintype.card ι) P := by
  let ε := eval x P/3
  have he : 0 < ε := by unfold ε;positivity
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp (evalContinuous P).continuousAt ε he
  obtain ⟨c,_,hc⟩ := bounds P
  obtain ⟨a,h1,h2⟩ := centers hx (c/ε) hδ
  have h3 : |eval (center a) P-eval x P| < ε := by
    simpa only [Real.dist_eq] using hnear h2
  have h4 := (abs_le.mp (hc a).2.2).1
  have h5 := (div_lt_iff₀ (mpos a)).mpr ((div_lt_iff₀' he).mp h1)
  have h6 : 0 < tilt a P := by
    have h7 := (abs_lt.mp h3).1
    unfold ε at *;linarith
  have h7 := (div_pos_iff_of_pos_right (cpos a)).mp h6
  have h8 := nonnegative (P-monomial a 1*P) (by
    intro y hy
    rw [map_sub,map_mul,eval_monomial,one_mul]
    apply sub_nonneg.mpr
    apply mul_le_of_le_one_left (h y hy)
    exact prod_le_one₀ (fun i _ => pow_nonneg (hy.1 i) _)
      (fun i _ => pow_le_one₀ (hy.1 i) (simplexBound hy i)))
  change 0 ≤ functional _ _ at h8
  rw [map_sub] at h8
  exact h7.trans_le (sub_nonneg.mp h8)

end Urn
end
end
end Multipartite
