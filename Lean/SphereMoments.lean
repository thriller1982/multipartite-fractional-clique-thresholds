module
public import SphereMean
public import Coefficients
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula
namespace Ball
open MeasureTheory Metric
open scoped Pointwise RealInnerProductSpace InnerProductSpace
variable {ι : Type} [Fintype ι]

def monValue (a : ι → ℕ) (x : UnitS ι) := ∏ i,x.val i ^ a i
theorem monContinuous (a : ι → ℕ) : Continuous (monValue a) := by
  unfold monValue
  fun_prop

theorem innerMoment (y : ι → ℝ) (m : ℕ) :
    mean (fun x : UnitS ι => ⟪WithLp.toLp 2 y,x.val⟫_ℝ ^ m) =
    ∑ a ∈ piAntidiag univ m,((Nat.multinomial univ a:ℝ) * mean (monValue a)) *
      ∏ i,y i ^ a i := by
  let f := fun (a : ι → ℕ) (x : UnitS ι) =>
    ((Nat.multinomial univ a:ℝ) * ∏ i,y i^a i)*monValue a x
  have he (x : UnitS ι) : ⟪WithLp.toLp 2 y,x.val⟫_ℝ ^ m = ∑ a ∈ piAntidiag univ m,f a x := by
    have hi : ⟪WithLp.toLp 2 y,x.val⟫_ℝ = ∑ i,y i*x.val i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct,mul_comm]
    rw [hi,sum_pow_eq_sum_piAntidiag]
    simp only [mul_pow,prod_mul_distrib,f,monValue,mul_assoc]
  simp_rw [he]
  rw [meanSum _ f fun a => continuous_const.mul (monContinuous a)]
  refine sum_congr rfl fun a _ => ?_
  unfold f
  rw [meanScale]
  ring

theorem monoProportional [Nonempty ι] (k : ℕ) :
    ∃ c : ℝ,∀ a : ι → ℕ,∑ i,a i = k →
      mean (monValue (twice a)) = c * ∏ i,oddProduct (a i) := by
  obtain ⟨b,hb⟩ := dotMoment (ι := ι) k
  refine ⟨b/oddProduct k,fun a ha => ?_⟩
  have h := matchCoeff k (fun p : ι → ℕ => (Nat.multinomial univ p:ℝ)*mean (monValue p))
    (fun p => b*Nat.multinomial univ p) (by
      intro y
      rw [← innerMoment,hb,EuclideanSpace.real_norm_sq_eq,sum_pow_eq_sum_piAntidiag,mul_sum]
      simp [mul_assoc]) a ha
  have he := oddMult a
  rw [ha] at he
  have hp : 0 < (Nat.multinomial univ (twice a):ℝ) := by exact_mod_cast Nat.multinomial_pos _ _
  have hq : 0 < oddProduct k := prod_pos fun _ _ => by positivity
  apply mul_left_cancel₀ hp.ne'
  rw [h]
  field_simp
  linarith only [congrArg (fun x : ℝ => b*x) he]

open Urn MvPolynomial

def squares (x : UnitS ι) (i : ι) := x.val i ^ 2

theorem sqSum (x : UnitS ι) : ∑ i,squares x i = 1 := by
  have h : ‖x.val‖ = 1 := by simp
  unfold squares
  rw [← EuclideanSpace.real_norm_sq_eq,h,one_pow]

theorem nextMono (a : Index ι) (i : ι) (x : UnitS ι) :
    monValue (twice (bump a i)) x = monValue (twice a) x * squares x i := by
  have he (j : ι) : x.val j ^ twice (bump a i) j =
      x.val j ^ twice a j * (if i = j then squares x i else 1) := by
    by_cases h : i = j
    · subst j;simp [bump,twice,squares,mul_add,pow_add]
    simp [bump,twice,h]
  unfold monValue
  simp_rw [he,prod_mul_distrib,prod_ite_eq_of_mem _ _ _ (mem_univ i)]

theorem momentMultiple [Nonempty ι] (k : ℕ) :
    ∃ s : ℝ,∀ a : Index ι,size a = k → mean (monValue (twice a)) = s*Urn.coeff a := by
  obtain ⟨c,hc⟩ := monoProportional (ι := ι) k
  let s := c * ∏ j ∈ range k,((Fintype.card ι:ℝ)+2*j)
  have he (a : Index ι) (ha : size a = k) : mean (monValue (twice a)) = s*Urn.coeff a := by
    have hp : 0 < ∏ j ∈ range k,((Fintype.card ι:ℝ)+2*j) := by
      have : 0 < Fintype.card ι := Fintype.card_pos
      exact prod_pos fun _ _ => by positivity
    rw [hc _ ha]
    unfold s Urn.coeff
    rw [ha]
    field_simp
  exact ⟨s,he⟩

theorem momentExact [Nonempty ι] (k : ℕ) :
    ∀ a : Index ι,size a = k → mean (monValue (twice a)) = Urn.coeff a := by
  induction k with
  | zero =>
    obtain ⟨s,he⟩ := momentMultiple (ι := ι) 0
    have h := he 0 (by simp [size])
    have hm : monValue (twice (0 : Index ι)) = fun _ => 1 := by
      funext x;simp [monValue,twice]
    rw [hm,meanConst] at h
    have hs : s = 1 := by simpa [Urn.coeff,size,oddProduct] using h.symm
    simpa only [hs,one_mul] using he
  | succ k ih =>
    obtain ⟨s,he⟩ := momentMultiple (ι := ι) (k+1)
    let a : Index ι := Finsupp.single (Classical.arbitrary ι) k
    have ha : size a = k := by simp [a,size,Finsupp.single_apply]
    have hg : (fun x => ∑ i,monValue (twice (bump a i)) x) = monValue (twice a) := by
      funext x
      simp only [nextMono,← mul_sum,sqSum,mul_one]
    have h := meanSum univ (fun i => monValue (twice (bump a i))) (fun i => monContinuous _)
    rw [hg,ih a ha] at h
    have hh (i : ι) := he (bump a i) (by rw [bsize,ha])
    simp only [hh,bcoeff,← mul_sum,centerSum,mul_one] at h
    have hs : s = 1 := mul_right_cancel₀ (cpos a).ne' (h.symm.trans (one_mul _).symm)
    simpa only [hs,one_mul] using he

theorem polynomialMean [Nonempty ι] (P : Poly ι) :
    mean (fun x : UnitS ι => eval (squares x) P) = moment (Fintype.card ι) P := by
  change _ = functional _ _
  have he : P = ∑ a ∈ P.support,monomial a (P.coeff a) := by
    exact (MvPolynomial.as_sum P)
  conv_lhs => arg 1; ext;rw [he,map_sum]
  conv_rhs => rw [he,map_sum]
  have hv (a : Index ι) (x : UnitS ι) :
      eval (squares x) (monomial a (P.coeff a)) = P.coeff a * monValue (twice a) x := by
    rw [eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [squares,monValue,twice,pow_mul]
  simp_rw [hv]
  rw [meanSum _ (fun a x => P.coeff a * monValue (twice a) x) (fun a => continuous_const.mul (monContinuous _))]
  refine sum_congr rfl fun a _ => ?_
  rw [meanScale,momentExact _ a rfl,monMoment]

end Ball

end Formula
end
end
end Multipartite
