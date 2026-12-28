module
public import SphereMoments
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

open MvPolynomial

def linCoord (g : Space ι ≃ₗᵢ[ℝ] Space ι) (i : ι) : Poly ι :=
  ∑ j : ι, X j * C (g (EuclideanSpace.single j 1) i)

theorem linCoordEval (g : Space ι ≃ₗᵢ[ℝ] Space ι) (x : UnitS ι) (i : ι) :
    eval (fun j => x.val j) (linCoord g i) = (rotate g x).val i := by
  have he : (∑ j,x.val j • (EuclideanSpace.single j (1:ℝ))) = x.val := by
    ext k
    simp [Pi.single_apply]
  have hf := congrArg (fun z => g z i) he
  simpa [linCoord,rotate,map_sum,map_smul] using hf

def substitute (g : Space ι ≃ₗᵢ[ℝ] Space ι) (P : Poly ι) : Poly ι :=
  ∑ a ∈ P.support,C (P.coeff a) * ∏ i,((linCoord g i)^2)^(a i)

theorem substituteEval (g : Space ι ≃ₗᵢ[ℝ] Space ι) (P : Poly ι) (x : UnitS ι) :
    eval (fun j => x.val j) (substitute g P) = eval (squares (rotate g x)) P := by
  conv_rhs => rw [MvPolynomial.as_sum P]
  unfold substitute
  rw [map_sum,map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [map_mul,eval_C,map_prod,map_pow,linCoordEval,squares]

theorem substituteDegree (g : Space ι ≃ₗᵢ[ℝ] Space ι) (P : Poly ι) :
    (substitute g P).totalDegree ≤ 2*P.totalDegree := by
  have he (i : ι) : ((linCoord g i)^2).totalDegree ≤ 2 := by
    have hh : (linCoord g i).totalDegree ≤ 1 :=
      sumDegree _ _ fun j => (totalDegree_mul _ _).trans (by simp)
    exact (totalDegree_pow _ _).trans (by omega)
  have hh (a : ι →₀ ℕ) (ha : a ∈ P.support) :
      (C (P.coeff a) * ∏ i,((linCoord g i)^2)^(a i)).totalDegree ≤ 2*P.totalDegree := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,zero_add]
    refine (prodDegree _ _).trans ?_
    have h := le_totalDegree ha
    rw [Finsupp.sum_fintype _ _ (by simp)] at h
    refine le_trans ?_ (Nat.mul_le_mul_left 2 h)
    rw [mul_sum]
    refine sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_
    rw [mul_comm 2]
    exact Nat.mul_le_mul_left _ (he i)
  unfold substitute
  generalize hS : P.support = S
  rw [hS] at hh
  clear hS
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (totalDegree_add _ _).trans (max_le (hh a (mem_insert_self _ _))
      (ih fun b hb => hh b (mem_insert_of_mem hb)))

end Ball

end Formula
end
end
end Multipartite
