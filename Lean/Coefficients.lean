module
public import MomentBound
public import Mathlib.Data.Nat.Choose.Multinomial
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

namespace Ball
open MvPolynomial
variable {ι : Type} [Fintype ι]

def twice (a : ι → ℕ) : ι → ℕ := fun i => 2*a i

omit [Fintype ι] in
theorem twiceInj : Function.Injective (twice (ι := ι)) := by
  intro a b h
  funext i
  have := congrFun h i
  unfold twice at this
  omega

def asPoly (S : Finset (ι → ℕ)) (f : (ι → ℕ) → ℝ) : Poly ι :=
  ∑ a ∈ S,monomial (Finsupp.equivFunOnFinite.symm a) (f a)

theorem asEval (S : Finset (ι → ℕ)) (f : (ι → ℕ) → ℝ) (x : ι → ℝ) :
    eval x (asPoly S f) = ∑ a ∈ S,f a * ∏ i,x i ^ (a i) := by
  unfold asPoly
  rw [map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

def evenPoly (S : Finset (ι → ℕ)) (f : (ι → ℕ) → ℝ) : Poly ι :=
  ∑ a ∈ S,monomial (Finsupp.equivFunOnFinite.symm (twice a)) (f a)

theorem evenEval (S : Finset (ι → ℕ)) (f : (ι → ℕ) → ℝ) (x : ι → ℝ) :
    eval x (evenPoly S f) = ∑ a ∈ S,f a * ∏ i,(x i ^ 2) ^ (a i) := by
  unfold evenPoly
  rw [map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [twice,pow_mul]

theorem matchCoeff (d : ℕ) (f g : (ι → ℕ) → ℝ)
    (h : ∀ x : ι → ℝ,(∑ a ∈ piAntidiag univ (2*d),f a * ∏ i,x i ^ a i) =
      ∑ a ∈ piAntidiag univ d,g a * ∏ i,(x i^2)^a i)
    (a : ι → ℕ) (ha : ∑ i,a i = d) : f (twice a) = g a := by
  have he : asPoly (piAntidiag univ (2*d)) f = evenPoly (piAntidiag univ d) g :=
    MvPolynomial.funext fun x => by rw [asEval,evenEval,h]
  have h1 : a ∈ piAntidiag univ d := by simp [ha]
  have h2 : twice a ∈ piAntidiag univ (2*d) := by
    exact mem_piAntidiag.mpr ⟨by change ∑ i,2*a i = _;rw [← mul_sum,ha],by simp⟩
  have hc := congrArg (fun P : Poly ι => P.coeff (Finsupp.equivFunOnFinite.symm (twice a))) he
  simpa [asPoly,evenPoly,coeff_monomial,twiceInj.eq_iff,h1,h2] using hc

theorem oddFact (d : ℕ) :
    ((2*d).factorial:ℝ) = 2^d * d.factorial * oddProduct d := by
  induction d with
  | zero => simp [oddProduct]
  | succ d ih =>
    rw [show 2*(d+1)=2*d+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ (2*d),
      Nat.factorial_succ d]
    unfold oddProduct at *
    rw [prod_range_succ,Nat.cast_mul,Nat.cast_mul,ih]
    push_cast
    ring

theorem oddMult (a : ι → ℕ) :
    (Nat.multinomial univ (twice a):ℝ)*(∏ i,oddProduct (a i)) =
      oddProduct (∑ i,a i) * Nat.multinomial univ a := by
  have h (b : ι → ℕ) : (∏ i,((b i).factorial:ℝ))*Nat.multinomial univ b =
      ((∑ i,b i).factorial:ℝ) := by exact_mod_cast Nat.multinomial_spec univ b
  have ht := h (twice a)
  have he : (∑ i,twice a i) = 2*∑ i,a i := by rw [mul_sum]; rfl
  rw [he,oddFact] at ht
  have hf (i : ι) : ((twice a i).factorial:ℝ) = 2^a i*(a i).factorial*oddProduct (a i) :=
    oddFact _
  simp_rw [hf,prod_mul_distrib,prod_pow_eq_pow_sum] at ht
  rw [← h a] at ht
  have hp : 0 < (∏ i,((a i).factorial:ℝ)) :=
    prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos _
  apply mul_left_cancel₀ (show (2:ℝ)^(∑ i,a i)*(∏ i,((a i).factorial:ℝ)) ≠ 0 by positivity)
  linarith only [ht]

end Ball

end Formula
end
end
end Multipartite
