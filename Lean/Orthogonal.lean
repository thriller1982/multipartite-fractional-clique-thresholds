module
public import SphereMean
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

variable [Nonempty ι] {f g : UnitS ι → ℝ}

omit [Nonempty ι] in
theorem meanAdd (hf : Continuous f) (hg : Continuous g) :
    mean (fun x => f x+g x) = mean f+mean g := by
  unfold mean
  rw [integral_add (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),add_div]

theorem sqMean (hf : Continuous f) : 0 ≤ mean (fun x => (f x)^2) := by
  rw [← meanConst (ι := ι) 0]
  exact meanLe continuous_const (hf.pow 2) (fun _ => sq_nonneg _)

theorem meanStrict (hf : Continuous f) (hn : f ≠ 0) : 0 < mean (fun x => (f x)^2) := by
  refine (sqMean hf).lt_of_ne ?_
  intro h
  have hz : ∫ x,f x ^ 2 ∂(Law ι) = 0 := by
    have hp := (ENNReal.toReal_pos (mt Measure.measure_univ_eq_zero.mp (Measure.toSphere_ne_zero
      (volume : Measure (Space ι)))) (measure_ne_top _ _)).ne'
    exact (div_eq_zero_iff.mp h.symm).resolve_right hp
  have hh := (integral_eq_zero_iff_of_nonneg (f := fun x => f x ^ 2)
    (fun x => sq_nonneg _) ((hf.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).mp hz
  have he : (fun x => f x ^ 2) = 0 := ((hf.pow 2).ae_eq_iff_eq (Law ι) continuous_zero).mp hh
  apply hn
  funext x
  simpa using congrFun he x

def perp (f g : UnitS ι → ℝ) (x : UnitS ι) :=
  g x + (-(mean (fun y => f y*g y))/mean (fun y => f y^2))*f x

omit [Nonempty ι] in
theorem perpContinuous (hf : Continuous f) (hg : Continuous g) : Continuous (perp f g) :=
  hg.add (continuous_const.mul hf)

theorem perpZero (hf : Continuous f) (hn : f ≠ 0) (hg : Continuous g) :
    mean (fun x => f x*perp f g x) = 0 := by
  let c := -(mean (fun y => f y*g y))/mean (fun y => f y^2)
  have he : (fun x => f x*perp f g x) = fun x => f x*g x+c*f x^2 := by
    funext x;unfold perp c;ring
  rw [he,meanAdd (by fun_prop) (by fun_prop),meanScale]
  unfold c
  rw [div_mul_cancel₀ _ (meanStrict hf hn).ne',add_neg_cancel]

omit [Nonempty ι] in
theorem pythagoras (hf : Continuous f) (hg : Continuous g) (a : ℝ)
    (h : mean (fun x => f x*g x) = 0) :
    mean (fun x => (a*f x+g x)^2) =
      a^2*mean (fun x => f x^2)+mean (fun x => g x^2) := by
  have he : (fun x => (a*f x+g x)^2) = fun x => a^2*f x^2+2*a*(f x*g x)+g x^2 := by
    funext x;ring
  rw [he,meanAdd (by fun_prop) (by fun_prop),meanAdd (by fun_prop) (by fun_prop),
    meanScale,meanScale,h,mul_zero,add_zero]

omit [Nonempty ι] in
theorem scalar {q v B y u a : ℝ} (hq : 0 < q) (hv : 0 ≤ v) (hb : 0 ≤ B)
    (hy : y^2 ≤ B*v) :
    (a*u+y)^2 ≤ (q⁻¹*u^2+B)*(a^2*q+v) := by
  rcases hv.eq_or_lt with h|h
  · subst v
    have : y = 0 := by nlinarith
    subst y
    field_simp
    nlinarith [mul_nonneg hb (sq_nonneg (a*q))]
  field_simp
  apply le_of_mul_le_mul_right _ h
  nlinarith only [sq_nonneg (a*q*y-u*v),mul_le_mul_of_nonneg_left hy (sq_nonneg (a*q)),
    mul_le_mul_of_nonneg_left hy (mul_nonneg hq.le h.le)]

end Ball

end Formula
end
end
end Multipartite
