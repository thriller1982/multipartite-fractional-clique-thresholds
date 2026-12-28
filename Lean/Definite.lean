module
public import Formal
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula
open MvPolynomial

theorem labelExists (hr : 3 ≤ r) (hn : 0 < n) : Nonempty (Label r n) := by
  apply Fintype.card_pos_iff.mp
  rw [cardLabel]
  have hc := Nat.choose_pos (show 2 ≤ r by omega)
  unfold R D
  positivity

theorem gStrict (hr : 3 ≤ r) (hn : 0 < n) (t : ℝ) (x : Mon r n → ℝ) (hx : x ≠ 0) :
    0 < moment (R r n) ((testPoly (affine t) x)^2) := by
  let := labelExists hr hn
  have h : ∃ w : Label r n → ℝ, (∀ i,0 < w i) ∧ eval w (testPoly (affine t) x) ≠ 0 := by
    by_contra! hh
    apply affineNonzero hr hn t hx
    apply MvPolynomial.funext_set (fun _ => Set.Ioi (0:ℝ)) (fun _ => Set.Ioi_infinite _)
    intro w hw
    rw [map_zero]
    exact hh w (fun i => hw i (Set.mem_univ _))
  obtain ⟨w,hw,he⟩ := h
  have hp := sum_pos (s := univ) (fun i _ => hw i) univ_nonempty
  let c := (∑ i,w i)⁻¹
  have hc : 0 < c := inv_pos.mpr hp
  have hs : Urn.simplex (c • w) := by
    refine ⟨fun i => (mul_pos hc (hw i)).le,?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,c,inv_mul_cancel₀ hp.ne']
  rw [← cardLabel]
  refine Urn.strictMoment _ (fun z _ => by rw [map_pow];exact sq_nonneg _) hs ?_
  rw [map_pow,affineEval,map_smul,scaleEval,← affineEval]
  exact sq_pos_of_ne_zero (mul_ne_zero (pow_ne_zero _ hc.ne') he)

theorem hPositive (hn : 0 < n) (x : Mon r n → ℝ) :
    0 ≤ moment (N r n) ((testPoly flatten x)^2) := by
  let : NeZero n := ⟨hn.ne'⟩
  rw [← cardWord]
  apply Urn.nonnegative
  intro z _
  rw [map_pow]
  exact sq_nonneg _

theorem strictG (hr : 3 ≤ r) (hn : 0 < n) (t : ℝ) : Gram.strict (G r n t) := by
  intro x hx
  unfold G
  rw [quadratic]
  exact gStrict hr hn t x hx

theorem unitG (hr : 3 ≤ r) (hn : 0 < n) (t : ℝ) : IsUnit (G r n t).det :=
  Gram.determinant (strictG hr hn t)

theorem positiveH (r : ℕ) (hn : 0 < n) : Gram.positive (H r n) := by
  intro x
  unfold H
  rw [quadratic]
  exact hPositive hn x

def RatioBounds : Prop := ∀ r n : ℕ, 3 ≤ r → r ≤ n → ∀ t : ℝ,0 ≤ t → t < 1 →
  let g := fun x : Mon r n → ℝ => moment (R r n) ((testPoly (affine t) x)^2)
  let h := fun x : Mon r n → ℝ => moment (N r n) ((testPoly flatten x)^2)
  (W r n ≤ t → ∀ x, h x ≤ Q r n * g x) ∧
  (t ≤ W r n-1/(n:ℝ) → ∃ x, x ≠ 0 ∧ g x ≤ 1 ∧
    (1+1/(4*(N r n:ℝ)^2))^(2*k r n) ≤ h x * (L (N r n):ℝ))

theorem comparisonsOfRatios (h : RatioBounds) : Comparisons := by
  intro r n hr hn t ht hu
  exact ⟨gStrict hr (by omega) t,hPositive (by omega),h r n hr hn t ht hu⟩

end Formula
end
end
end Multipartite
