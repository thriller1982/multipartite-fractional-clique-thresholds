module
public import Features
public import Frame
public import Substitute
public import SquareRoot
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

theorem squareRootPoint {z : ι → ℝ} (hz : Urn.simplex z) :
    ∃ x : UnitS ι,squares x = z := by
  let y : Space ι := WithLp.toLp 2 (fun i => Real.sqrt (z i))
  have he (i) : y i ^ 2 = z i := Real.sq_sqrt (hz.1 i)
  have hn : ‖y‖^2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [he,hz.2]
  have hy : y ∈ sphere (0 : Space ι) 1 := by
    rw [mem_sphere,dist_zero_right]
    nlinarith [norm_nonneg y]
  exact ⟨⟨y,hy⟩,funext he⟩

theorem maxMoment : MaxMoment := by
  intro κ hk hne d P hd z hz
  obtain ⟨y,hy⟩ := squareRootPoint hz
  obtain ⟨x,hx⟩ := framePoint (features κ (2*d))
    (fun a : κ →₀ ℕ => monValue (ι := κ) a) (fun a => monContinuous _)
  have hn : ‖x.val‖ = ‖y.val‖ := by simp
  let g := (ℝ ∙ (x.val-y.val))ᗮ.reflection
  have hg : rotate g x = y := Subtype.ext (Submodule.reflection_sub hn)
  let q := substitute g P
  have hq : q.totalDegree ≤ 2*d := (substituteDegree _ _).trans (Nat.mul_le_mul_left _ hd)
  have he (v : UnitS κ) :
      (∑ a ∈ features κ (2*d),q.coeff a * monValue a v) =
      eval (squares (rotate g v)) P :=
    (featureExpansion q _ hq v).symm.trans (substituteEval g P v)
  have hv := hx (fun a => q.coeff a)
  simp_rw [he,hg,hy] at hv
  have hc : Continuous (fun a : UnitS κ => eval (squares a) (P^2)) :=
    (Urn.evalContinuous (P^2)).comp (by unfold squares;fun_prop)
  have hm := meanRot g hc
  rw [polynomialMean] at hm
  simp only [map_pow] at hm
  rw [hm] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast featureCount (ι := κ) (2*d))
    (Urn.nonnegative _ fun a _ => by rw [map_pow];exact sq_nonneg _))

end Ball

theorem momentRatios : RatioBounds := ratiosOfMax Ball.maxMoment

end Formula

theorem comparison : Comparison :=
  compareOnly (Formula.comparisonsOfRatios Formula.momentRatios)

theorem lastStep (hs : Sample.Stratified) : MainResult :=
  ⟨comparison,uniformOnly hs,fun m hm => errorLower (by omega)⟩

namespace Formula

end Formula
end
end
end Multipartite
