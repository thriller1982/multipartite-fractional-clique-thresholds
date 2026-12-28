module
public import Packing
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Signs
open Real
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def root (z : ℝ) := z^((8:ℝ)⁻¹)
theorem rootPow {z : ℝ} (hz : 0 ≤ z) : (root z)^8 = z := by
  simpa [root] using rpow_inv_natCast_pow hz (by decide : (8:ℕ) ≠ 0)

theorem rootPos {z : ℝ} (hz : 0 < z) : 0 < root z := rpow_pos_of_pos hz _
theorem rootNonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ root z := rpow_nonneg hz _

theorem rootMul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    root (x*y) = root x * root y := Real.mul_rpow hx hy

theorem parameters {a M V : ℝ} (ha : 0 < a) (ham : a ≤ M) (hv : 0 < V) :
    ∃ d B : ℝ,1 ≤ d ∧ M*(2*exp (-d)) ≤ a/32 ∧ 0 < B ∧
      min a V ≤ B^2 ∧ 4*d*B ≤ 64*root (a*M*V^2) := by
  have hm := ha.trans_le ham
  let q := 64*M/a
  have hq : 1 ≤ q := by unfold q;rw [le_div_iff₀ ha];linarith
  have hq' : 0 < q := by linarith
  let u := root q
  have hu : 0 < u := rootPos hq'
  have he : u^8 = q := rootPow hq'.le
  have h1 : 1 ≤ u := le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) hu.le (by rw [he,one_pow];exact hq)
  let B := √(√(a*V))
  have hp : 0 < B := by unfold B;positivity
  have hB : B^2 = √(a*V) := sq_sqrt (by positivity)
  have hB' : B^8 = (a*V)^2 := by
    rw [show 8 = (2*2)*2 by decide,pow_mul,pow_mul,hB,sq_sqrt (by positivity)]
  refine ⟨8*u,B,by linarith,?_,hp,?_,?_⟩
  · have h2 : q ≤ exp (8*u) := by
      rw [← he,show (8:ℝ) = ((8:ℕ):ℝ) by norm_num,exp_natCast_mul]
      exact pow_le_pow_left₀ hu.le (by linarith [add_one_le_exp u]) _
    rw [exp_neg]
    unfold q at h2
    field_simp
    linarith [(div_le_iff₀ ha).mp h2]
  · rw [hB]
    apply le_sqrt_of_sq_le
    rcases le_total a V with h|h
    · rw [min_eq_left h];nlinarith
    · rw [min_eq_right h];nlinarith
  · apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0)
      (mul_nonneg (by norm_num) (rootNonneg (by positivity)))
    rw [mul_pow,mul_pow,mul_pow,he,hB',mul_pow 64,rootPow (by positivity)]
    unfold q
    field_simp
    norm_num

theorem partialSigns [Nonempty ι] {V : ℝ} (hv : 0 < V)
    (hc : Fintype.card ι ≤ Fintype.card κ)
    (X : κ → ι → ℝ) (h1 : ∀ j i,|X j i| ≤ 1) (h2 : ∀ j,∑ i,X j i^2 ≤ V) :
    ∃ s t : ι → Bool, 4*(univ.filter (fun i => s i ≠ t i)).card > Fintype.card ι ∧
      ∀ j, |(total (X j) s-total (X j) t)/2| ≤
      64*root ((Fintype.card ι:ℝ)*Fintype.card κ*V^2) := by
  obtain ⟨d,B,hd,hb,hp,h3,h4⟩ := parameters
    (show (0:ℝ) < Fintype.card ι by exact_mod_cast Fintype.card_pos)
    (show (Fintype.card ι:ℝ) ≤ Fintype.card κ by exact_mod_cast hc) hv
  let Y (j : κ) (i : ι) := X j i/B
  have hy (j) : ∑ i,Y j i^2 ≤ 1 := by
    have h5 : ∑ i,X j i^2 ≤ (Fintype.card ι:ℝ) := by
      have hl (i) : X j i^2 ≤ 1 := by
        have h := abs_le.mp (h1 j i);nlinarith
      simpa using (sum_le_sum (s := univ) fun i _ => hl i)
    simp only [Y,div_pow]
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv,div_le_one (by positivity)]
    exact (le_min h5 (h2 j)).trans h3
  obtain ⟨s,t,hst,h5⟩ := collision Y hy hd hb
  refine ⟨s,t,hst,?_⟩
  intro j
  have eq (z) : total (Y j) z = total (X j) z / B := by
    simp [total,Y,div_eq_mul_inv,sum_mul,mul_right_comm]
  have h6 := h5 j
  rw [eq,eq,← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp] at h6
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

end Signs
end
end
end Multipartite
