module
public import MomentBound
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Data.Nat.Choose.Multinomial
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

abbrev Space (ι : Type) [Fintype ι] := EuclideanSpace ℝ ι
abbrev UnitS (ι : Type) [Fintype ι] := sphere (0 : Space ι) 1
abbrev Law (ι : Type) [Fintype ι] := (volume : Measure (Space ι)).toSphere

def rotate (g : Space ι ≃ₗᵢ[ℝ] Space ι) (x : UnitS ι) : UnitS ι :=
  ⟨g x.val,by simp⟩

theorem rotateContinuous (g : Space ι ≃ₗᵢ[ℝ] Space ι) : Continuous (rotate g) :=
  (g.continuous.comp continuous_subtypeVal).subtype_mk _

theorem invariance (g : Space ι ≃ₗᵢ[ℝ] Space ι) :
    MeasurePreserving (rotate g) (Law ι) (Law ι) := by
  refine ⟨(rotateContinuous g).measurable,?_⟩
  ext s hs
  rw [Measure.map_apply (rotateContinuous g).measurable hs,
    Measure.toSphere_apply' _ ((rotateContinuous g).measurable hs),Measure.toSphere_apply' _ hs]
  congr 1
  have he : Set.Ioo (0:ℝ) 1 • (Subtype.val '' (rotate g ⁻¹' s)) =
      g ⁻¹' (Set.Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
    ext y
    constructor
    · rintro ⟨t,ht,_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨t,ht,_,⟨rotate g x,hx,rfl⟩,(map_smul g t x.val).symm⟩
    · rintro ⟨t,ht,_,⟨x,hx,rfl⟩,he⟩
      refine ⟨t,ht,_,⟨rotate g.symm x,?_,rfl⟩,?_⟩
      · change rotate g (rotate g.symm x) ∈ s
        simpa [rotate] using hx
      apply g.injective
      simp [rotate,he]
  rw [he]
  exact g.measurePreserving.measure_preimage_emb g.toHomeomorph.measurableEmbedding _

def mean (f : UnitS ι → ℝ) : ℝ :=
  (∫ x,f x ∂(Law ι)) / (Law ι).real Set.univ

theorem meanRot (g : Space ι ≃ₗᵢ[ℝ] Space ι) {f : UnitS ι → ℝ} (hf : Continuous f) :
    mean (fun x => f (rotate g x)) = mean f := by
  unfold mean
  rw [← integral_map (rotateContinuous g).aemeasurable hf.aestronglyMeasurable,
    (invariance g).map_eq]

theorem meanSum {κ : Type} (s : Finset κ) (f : κ → UnitS ι → ℝ)
    (hf : ∀ i,Continuous (f i)) :
    mean (fun x => ∑ i ∈ s,f i x) = ∑ i ∈ s,mean (f i) := by
  simp only [mean,integral_finsetSum _ fun i _ => (hf i).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _),div_eq_mul_inv,sum_mul]

theorem meanScale (c : ℝ) (f : UnitS ι → ℝ) :
    mean (fun x => c*f x) = c*mean f := by
  simp only [mean,integral_const_mul,mul_div_assoc]

theorem meanConst [Nonempty ι] (c : ℝ) : mean (fun _ : UnitS ι => c) = c := by
  have hp : (Law ι).real Set.univ ≠ 0 := by
    exact (ENNReal.toReal_pos (mt Measure.measure_univ_eq_zero.mp (Measure.toSphere_ne_zero _))
      (measure_ne_top _ _)).ne'
  rw [mean,integral_const,smul_eq_mul,mul_comm,mul_div_cancel_right₀ c hp]


theorem meanLe {f g : UnitS ι → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x,f x ≤ g x) : mean f ≤ mean g := by
  exact div_le_div_of_nonneg_right (integral_mono
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) h)
    measureReal_nonneg

theorem dotMoment [Nonempty ι] (k : ℕ) :
    ∃ c : ℝ, ∀ y : Space ι, mean (fun x : UnitS ι => ⟪y,x.val⟫_ℝ^(2*k)) = c*(‖y‖^2)^k := by
  let i : ι := Classical.arbitrary ι
  let e : Space ι := EuclideanSpace.single i 1
  have he : ‖e‖ = 1 := by simp [e]
  refine ⟨mean (fun x : UnitS ι => ⟪e,x.val⟫_ℝ^(2*k)),fun y => ?_⟩
  let v := ‖y‖ • e
  have hv : ‖y‖ = ‖v‖ := by simp [v,norm_smul,he]
  let g := (ℝ ∙ (y-v))ᗮ.reflection
  have hg : g y = v := Submodule.reflection_sub hv
  have hrot := meanRot g (f := fun x => ⟪v,x.val⟫_ℝ^(2*k)) (by fun_prop)
  have h (x : UnitS ι) : ⟪v,(rotate g x).val⟫_ℝ = ⟪y,x.val⟫_ℝ := by
    change ⟪v,g x.val⟫_ℝ = _
    rw [← hg,g.inner_map_map]
  simp_rw [h] at hrot
  rw [hrot]
  simp only [v,real_inner_smul_left,mul_pow,meanScale,pow_mul]
  ring

end Ball

end Formula
end
end
end Multipartite
