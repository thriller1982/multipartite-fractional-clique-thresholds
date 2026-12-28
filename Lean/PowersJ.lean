module
public import Witness
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

open MvPolynomial

def frequencies (p : Fin (k r n) → J r n) : Mon r n :=
  ⟨fun j => ⟨(univ.filter fun i => p i = j).card,by
    have h := card_filter_le univ (fun i => p i = j)
    rw [card_univ,Fintype.card_fin] at h
    omega⟩,by
    simpa using (sum_fiberwise univ p (fun _ => (1:ℕ)))⟩

theorem powerForm (w : J r n → ℝ) :
    ∃ x : Mon r n → ℝ, ∀ z : Word r n → ℝ,
      (∑ a : Mon r n,x a * ∏ j : J r n,z j.val^(a.val j).val) = (evalJ w z)^k r n := by
  let d := fun j => (n:ℝ)^(r-2)*w j
  let f := fun p : Fin (k r n) → J r n => ∏ i,d (p i)
  refine ⟨fun a => ∑ p ∈ univ.filter (fun p => frequencies p = a),f p,fun z => ?_⟩
  have he : evalJ w z = ∑ j : J r n,d j*z j.val := by simp [evalJ,d,mul_sum,mul_assoc]
  rw [he,Fintype.sum_pow,← sum_fiberwise univ frequencies (fun p => ∏ i,(d (p i)*z (p i).val))]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [← (mem_filter.mp hp).2,prod_mul_distrib]
  have h := prod_fiberwise' univ p (fun j => z j.val)
  simp only [prod_const] at h
  exact congrArg (f p * ·) h

theorem evalForm (w : J r n → ℝ) :
    ∃ x : Mon r n → ℝ, ∀ (ι : Type) [Fintype ι] (F : Word r n → Poly ι) (z : ι → ℝ),
      eval z (testPoly F x) = (evalJ w (fun a => eval z (F a)))^k r n := by
  obtain ⟨x,hx⟩ := powerForm w
  refine ⟨x,fun ι _ F z => ?_⟩
  simpa only [testPoly,mon,smul_eq_C_mul,map_sum,map_mul,map_prod,map_pow,eval_C] using
    hx (fun a => eval z (F a))

theorem evalMix (w : J r n → ℝ) (t : ℝ) (z : Label r n → ℝ) :
    evalJ w (fun a => eval z (affine t a)) = ∑ l,z l * evalJ w (point t l) := by
  simp only [evalJ,affine,map_sum,map_mul,eval_C,eval_X,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun u _ => by ring

end Formula
end
end
end Multipartite
