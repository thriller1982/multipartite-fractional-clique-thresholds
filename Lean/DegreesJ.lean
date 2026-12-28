module
public import PowersJ
public import Mathlib.Algebra.MvPolynomial.CommRing
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

open MvPolynomial

variable {ι κ : Type}

theorem sumDegree (s : Finset κ) (f : κ → Poly ι) {d : ℕ}
    (h : ∀ i,(f i).totalDegree ≤ d) : (∑ i ∈ s,f i).totalDegree ≤ d := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (totalDegree_add _ _).trans (max_le (h i) ih)

theorem prodDegree (s : Finset κ) (f : κ → Poly ι) :
    (∏ i ∈ s,f i).totalDegree ≤ ∑ i ∈ s,(f i).totalDegree := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

theorem testDegree (F : Word r n → Poly ι) {d : ℕ} (h : ∀ a,(F a).totalDegree ≤ d)
    (x : Mon r n → ℝ) : (testPoly F x).totalDegree ≤ k r n*d := by
  apply sumDegree
  intro a
  rw [smul_eq_C_mul]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  unfold mon
  refine (prodDegree _ _).trans ?_
  conv_rhs => rw [← a.property,sum_mul]
  exact sum_le_sum fun j _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (h _))

theorem affineDegree (t : ℝ) (a : Word r n) : (affine t a).totalDegree ≤ 1 := by
  apply sumDegree
  intro l
  exact (totalDegree_mul _ _).trans (by simp)

theorem projectDegree (a : Word r n) : (project a).totalDegree ≤ 1 := by
  have he (I : Finset (Fin r)) : (average I a).totalDegree ≤ 1 := by
    unfold average
    dsimp only
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,zero_add]
    exact sumDegree _ _ fun i => by simp
  unfold project
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_sub _ _).trans
    (max_le (sumDegree _ _ fun _ => he _) ((totalDegree_mul _ _).trans ?_)))
    ((totalDegree_mul _ _).trans ?_))
  · rw [totalDegree_C,zero_add]
    exact sumDegree _ _ fun _ => he _
  rw [totalDegree_C,zero_add]
  exact he _

theorem flattenDegree (a : Word r n) : (flatten a).totalDegree ≤ 2*N r n^4+1 := by
  let u : Poly (Word r n) := C (N r n:ℝ)⁻¹
  let S : Poly (Word r n) := ∑ b : Word r n,(X b-project b)^2
  have hu : u.totalDegree = 0 := totalDegree_C _
  have hs : S.totalDegree ≤ 2 := by
    apply sumDegree
    intro b
    refine (totalDegree_pow _ _).trans ?_
    have hb := (totalDegree_sub (X b) (project b)).trans (max_le (by simp) (projectDegree b))
    omega
  have he : (1-u^2).totalDegree ≤ 0 := by
    refine (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_pow _ _).trans ?_))
    simp [hu]
  have hf : ((1-S)^(N r n^4)).totalDegree ≤ 2*N r n^4 := by
    rw [mul_comm]
    exact (totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ ((totalDegree_sub _ _).trans (max_le (by simp) hs)))
  have hg : (project a-u).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (projectDegree a) (by simp [hu]))
  have hj := (totalDegree_mul _ _).trans (Nat.add_le_add he hf)
  exact (totalDegree_add _ _).trans (max_le (hu.le.trans (Nat.zero_le _))
    ((totalDegree_mul _ _).trans (Nat.add_le_add (by simpa using hj) hg)))

end Formula
end
end
end Multipartite
