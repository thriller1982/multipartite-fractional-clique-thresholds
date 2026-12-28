module
public import Orthogonal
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

variable [Nonempty ι] {κ : Type}

theorem frame (s : Finset κ) (f : κ → UnitS ι → ℝ) (hf : ∀ i,Continuous (f i)) :
    ∃ B : UnitS ι → ℝ, Continuous B ∧ (∀ x,0 ≤ B x) ∧ mean B ≤ s.card ∧
      ∀ c : κ → ℝ,∀ x : UnitS ι,(∑ i ∈ s,c i*f i x)^2 ≤
        B x*mean (fun y => (∑ i ∈ s,c i*f i y)^2) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨fun _ => 0,continuous_const,fun _ => le_rfl,?_,by simp⟩
    rw [meanConst];simp
  | @insert i s hi ih =>
    by_cases h : f i = 0
    · obtain ⟨B,hb,hp,hm,he⟩ := ih f hf
      refine ⟨B,hb,hp,hm.trans (by simp [card_insert_of_notMem hi]),fun c x => ?_⟩
      simpa [sum_insert hi,h] using he c x
    let g := fun j => perp (f i) (f j)
    have hg (j) : Continuous (g j) := perpContinuous (hf i) (hf j)
    obtain ⟨B,hb,hp,hm,he⟩ := ih g hg
    let q := mean (fun x => f i x ^ 2)
    have hq : 0 < q := meanStrict (hf i) h
    refine ⟨fun x => q⁻¹*f i x^2+B x,by fun_prop,
      fun x => add_nonneg (mul_nonneg (inv_pos.mpr hq).le (sq_nonneg _)) (hp x),?_,?_⟩
    · rw [meanAdd (by fun_prop) hb,meanScale,inv_mul_cancel₀ hq.ne',card_insert_of_notMem hi]
      push_cast;linarith
    intro c x
    let a := c i - ∑ j ∈ s,c j * (-(mean (fun y => f i y*f j y))/q)
    let G := fun y => ∑ j ∈ s,c j*g j y
    have hG : Continuous G := by unfold G;fun_prop
    have h1 (y : UnitS ι) : (∑ j ∈ insert i s,c j*f j y) = a*f i y + G y := by
      rw [sum_insert hi]
      simp only [G,g,perp,mul_add,sum_add_distrib,a,sub_mul,sum_mul,mul_assoc,q]
      ring
    have h2 : mean (fun y => f i y * G y) = 0 := by
      let F := fun j y => c j * (f i y * g j y)
      have hF : (fun y => f i y * G y) = fun y => ∑ j ∈ s,F j y := by
        funext y
        simp only [G,mul_sum,F,mul_left_comm]
      rw [hF,meanSum s F (by intro j;unfold F;fun_prop)]
      refine sum_eq_zero fun j _ => ?_
      unfold F g
      rw [meanScale,perpZero (hf i) h (hf j),mul_zero]
    simp_rw [h1]
    rw [pythagoras (hf i) hG a h2]
    exact scalar hq (sqMean hG) (hp x) (he c x)

theorem framePoint (s : Finset κ) (f : κ → UnitS ι → ℝ) (hf : ∀ i,Continuous (f i)) :
    ∃ x : UnitS ι,∀ c : κ → ℝ,(∑ i ∈ s,c i*f i x)^2 ≤
        s.card*mean (fun y => (∑ i ∈ s,c i*f i y)^2) := by
  obtain ⟨B,hb,_,hm,he⟩ := frame s f hf
  have ha : (Set.univ : Set (UnitS ι)).Nonempty := by
    let i : ι := Classical.arbitrary ι
    exact ⟨⟨EuclideanSpace.single i 1,by simp⟩,Set.mem_univ _⟩
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn ha hb.continuousOn
  have hp : B x ≤ mean B :=
    (meanConst (ι := ι) (B x)).symm.le.trans (meanLe continuous_const hb fun y => hx (Set.mem_univ y))
  exact ⟨x,fun c => (he c x).trans (mul_le_mul_of_nonneg_right (hp.trans hm)
    (sqMean (f := fun y => ∑ i ∈ s,c i * f i y) (by fun_prop)))⟩

end Ball

end Formula
end
end
end Multipartite
