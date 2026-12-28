module
public import Fibers
public import Mathlib.Algebra.MvPolynomial.Funext
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula
open MvPolynomial

def exponent (a : Mon r n) : J r n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (a.val i).val)

theorem exponentInj : Function.Injective (exponent (r := r) (n := n)) := by
  intro a b h
  apply Subtype.ext
  funext i
  apply Fin.ext
  exact DFunLike.congr_fun h i

def formal (x : Mon r n → ℝ) : Poly (J r n) :=
  ∑ a,monomial (exponent a) (x a)

theorem recover (x : Mon r n → ℝ) (a : Mon r n) :
    (formal x).coeff (exponent a) = x a := by
  simp [formal,coeff_monomial,exponentInj.eq_iff]

theorem formalEval (x : Mon r n → ℝ) (z : J r n → ℝ) :
    eval z (formal x) = ∑ a,x a * ∏ i,z i^(a.val i).val := by
  unfold formal
  rw [map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

theorem affineEval (x : Mon r n → ℝ) (t : ℝ) (w : Label r n → ℝ) :
    eval w (testPoly (affine t) x) = eval (coordinates t w) (formal x) := by
  rw [formalEval]
  simp [testPoly,mon,smul_eq_C_mul,coordEval]

theorem scaleEval (x : Mon r n → ℝ) (z : J r n → ℝ) (c : ℝ) :
    eval (c • z) (formal x) = c^(k r n) * eval z (formal x) := by
  rw [formalEval,formalEval,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
    a.property]
  ring

theorem affineNonzero (hr : 3 ≤ r) (hn : 0 < n) (t : ℝ) {x : Mon r n → ℝ} (hx : x ≠ 0) :
    testPoly (affine t) x ≠ 0 := by
  intro h
  have he : formal x = 0 := by
    apply MvPolynomial.funext
    intro z
    obtain ⟨w,rfl⟩ := coordsOnto hr hn t z
    rw [← affineEval,h,map_zero,map_zero]
  apply hx
  funext a
  rw [← recover x a,he]
  simp

end Formula
end
end
end Multipartite
