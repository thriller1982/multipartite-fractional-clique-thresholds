module
public import Scale
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}


open Formula

def traceValue (r n : ℕ) (t : ℝ) := Matrix.trace ((G r n t)⁻¹ * H r n)

def TraceBounds : Prop := ∀ r n : ℕ,3 ≤ r → r ≤ n → ∀ t : ℝ, 0 ≤ t → t < 1 →
  0 ≤ traceValue r n t ∧
  (W r n ≤ t → traceValue r n t ≤ (Q r n:ℝ)^2) ∧
  (t ≤ W r n-1/(n:ℝ) →
    (1+1/(4*(N r n:ℝ)^2))^(2*k r n) ≤ traceValue r n t * (L (N r n):ℝ))

theorem traceProfile {T q x : ℝ} (hx : 0 < x) (hq : x ≤ q) (ht : 0 ≤ T) :
    (0 ≤ T/(q^3+T) ∧ T/(q^3+T) ≤ 1) ∧
    (T ≤ q^2 → T/(q^3+T) ≤ 1/x) ∧
    (q^4 ≤ T → 1-1/x ≤ T/(q^3+T)) := by
  have h : 0 < q := hx.trans_le hq
  have hd : 0 < q^3+T := by positivity
  refine ⟨⟨by positivity,(div_le_iff₀ hd).mpr (by linarith [pow_pos h 3])⟩,?_,?_⟩
  · intro hu
    rw [div_le_div_iff₀ hd hx]
    nlinarith only [ht,mul_le_mul hu hq hx.le (sq_nonneg q)]
  · intro hl
    rw [le_div_iff₀ hd]
    field_simp
    nlinarith only [hl,mul_le_mul_of_nonneg_right hq (pow_pos h 3).le,pow_pos h 3]

theorem profileFromTrace (hb : TraceBounds) : ProfileAccuracy := by
  intro r n hr hn t ht ht'
  obtain ⟨ha,hl,hu⟩ := hb r n hr hn t ht ht'
  have hx : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq : (n:ℝ) ≤ Q r n := by exact_mod_cast (qBounds hr hn).1
  obtain ⟨ha',hl',hu'⟩ := traceProfile hx hq ha
  refine ⟨ha',fun h => hl' (hl h),fun h => hu' ?_⟩
  have hp : 0 < (L (N r n):ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right (N r n) ((4*(N r n)^4+2)*(N r n)^6))
  exact le_of_mul_le_mul_right ((amplifyQ hr hn).trans (hu h)) hp

theorem fromTrace (hf : FixedParts) (hg : GrowingParts) (hb : TraceBounds) :
    MainResult := remaining hf hg (profileFromTrace hb)

end
end
end Multipartite
