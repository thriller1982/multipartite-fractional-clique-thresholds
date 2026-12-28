module
public import Amplified
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

theorem lowerWitness (hr : 3 ≤ r) (hn : r ≤ n) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hw : t ≤ W r n-1/(n:ℝ)) :
    ∃ (w : J r n → ℝ) (z : Word r n → ℝ), Urn.simplex z ∧
      (∀ l : Label r n,0 ≤ evalJ w (point t l) ∧ evalJ w (point t l) ≤ 1) ∧
      1+1/(4*(N r n:ℝ)^2) ≤ evalJ w (fun a => MvPolynomial.eval z (flatten a)) := by
  have hn' : 0 < n := by omega
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn'
  obtain ⟨T,c,hT,ha,hc,hm,he⟩ := tightPrice hr hn' ht hw
  let U := complement T t ht ht'
  have hu : Regular U := by
    intro i x j k hij hik
    unfold U
    rw [complementAvg _ _ _ _ hn',complementAvg _ _ _ _ hn',hT i x j k hij hik]
  obtain ⟨w,h⟩ := signedJ hr hn' hu
  let s := (∑ b,c b)*(n:ℝ)^(r-2)
  have hs : 0 < s := mul_pos hm (by positivity)
  let z := fun a => s⁻¹*wordPrice c a
  have hz : Urn.simplex z := by
    refine ⟨fun a => mul_nonneg (inv_pos.mpr hs).le (hc a),?_⟩
    unfold z
    rw [← mul_sum,priceMass hr hn']
    exact inv_mul_cancel₀ hs.ne'
  have hf : proj z = z := by
    simpa [z,priceFixed hr] using projMix hr (wordPrice c) 0 s⁻¹
  refine ⟨w,z,hz,affineBound hr hn' T t ht ht' ha h,?_⟩
  let i : Fin r := ⟨0,by omega⟩
  let j : Fin r := ⟨1,by omega⟩
  have h0 : 0 ≤ evalJ w (fun _ => (N r n:ℝ)⁻¹) := by
    rw [evalUniform hr hn' (T := U) h i j (by simp [i,j,Fin.ext_iff])]
    exact div_nonneg (sum_nonneg fun x _ =>
      div_nonneg (sum_nonneg fun y _ => (U.bounds _ _ _ _).1) hp.le) hp.le
  have h1 : 1+(1-t)/(2*n*D r n:ℝ) ≤ evalJ w z := by
    have e : evalJ w z = s⁻¹*evalJ w (wordPrice c) := by
      simp only [evalJ,z,mul_left_comm (w _) s⁻¹,← mul_sum]
      ring
    have h2 (b : Double r n) : c b*entry U b = c b-(1-t)*(c b*entry T b) := by
      change c b*(1-(1-t)*entry T b) = _
      ring
    rw [e,evalWord (T := U) h]
    simp_rw [h2]
    rw [sum_sub_distrib,← mul_sum,le_inv_mul_iff₀ hs]
    unfold s
    have hh := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr ht'.le)) (pow_nonneg hp.le (r-2))
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh]
  have h2 := amplifyGap hr hn hw h0 h1
  refine h2.trans_eq ?_
  simp only [evalJ,flatOnSection hf,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

end Formula
end
end
end Multipartite
